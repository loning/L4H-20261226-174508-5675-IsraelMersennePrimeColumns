import Mathlib
import Target

open scoped BigOperators

namespace IsraelColumn

private def block (j : ℕ) : ℕ := 2 ^ j - 1

private def place (j : ℕ) : ℕ := 10 ^ (Nat.digits 10 (block j)).length

private theorem block_pos {j : ℕ} (hj : 0 < j) : 0 < block j := by
  have ht := Nat.lt_two_pow_self (n := j)
  unfold block
  omega

private theorem two_dvd_place {j : ℕ} (hj : 0 < j) : 2 ∣ place j := by
  apply dvd_pow (by decide : 2 ∣ 10)
  have hdigit : 0 < (Nat.digits 10 (block j)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact block_pos hj
  exact hdigit.ne'

private theorem concat_odd {j : ℕ} (hj : 0 < j) (k : ℕ) : Odd (israelConcat k j) := by
  have hd : 2 ∣ (2 : ℕ) ^ j := dvd_pow_self 2 hj.ne'
  have hpos := Nat.two_pow_pos j
  have hb : Odd (block j) := by
    rw [Nat.odd_iff]
    unfold block
    omega
  change Odd (block k * place j + block j)
  exact (even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (two_dvd_place hj) _)).add_odd hb

private theorem concat_strict (j : ℕ) : StrictMono (fun k ↦ israelConcat k j) := by
  intro a b hab
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) hab
  have hpos := Nat.two_pow_pos a
  change block a * place j + block j < block b * place j + block j
  apply Nat.add_lt_add_right
  apply Nat.mul_lt_mul_of_pos_right _ (by unfold place; positivity)
  unfold block
  omega

/-- In a fixed positive column, an arbitrary row and its concatenation recur
simultaneously modulo the column exponent and any prescribed odd modulus. -/
theorem late_residue {j m : ℕ} (hj : 0 < j) (hm : Odd m) (a B : ℕ) :
    ∃ k : ℕ, B < k ∧ a < k ∧ k ≡ a [MOD j] ∧
      israelConcat k j ≡ israelConcat a j [MOD m] := by
  have hφ := Nat.totient_pos.mpr hm.pos
  let t := j * (B + 1)
  have ht : B < t := Nat.le_mul_of_pos_left (B + 1) hj
  let k := a + m.totient * t
  have hk : t ≤ m.totient * t := Nat.le_mul_of_pos_left t hφ
  have hpow : (2 : ℕ) ^ k ≡ 2 ^ a [MOD m] := by
    dsimp [k]
    rw [pow_add, pow_mul]
    simpa using ((Nat.ModEq.pow_totient hm.coprime_two_left).pow t).mul_left (2 ^ a)
  have hblock : block k ≡ block a [MOD m] :=
    Nat.ModEq.sub (Nat.two_pow_pos _) (Nat.two_pow_pos _) hpow (Nat.ModEq.refl 1)
  refine ⟨k, by dsimp [k]; omega, by dsimp [k]; omega, ?_, ?_⟩
  · dsimp [k, t]
    rw [show m.totient * (j * (B + 1)) = j * (m.totient * (B + 1)) by ring]
    exact (Nat.ModEq.refl a).add ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right j _)))
  · exact (hblock.mul_right (place j)).add (Nat.ModEq.refl (block j))

/-- Above any row bound and in the same exponent class as a prescribed row,
one can factor an entry as the prescribed entry times a nontrivial quotient
avoiding every prime in a prescribed finite set. -/
theorem late_quotient_avoids {j : ℕ} (hj : 0 < j) (a B : ℕ) (P : Finset ℕ) :
    ∃ k q : ℕ, B < k ∧ k ≡ a [MOD j] ∧ 1 < q ∧
      israelConcat k j = israelConcat a j * q ∧
      ∀ p ∈ P, Nat.Prime p → ¬ p ∣ q := by
  let S := P.filter fun p ↦ p.Prime ∧ p ≠ 2
  let d := ∏ p ∈ S, p
  have hdpos : 0 < d := Finset.prod_pos fun p hp ↦ ((Finset.mem_filter.mp hp).2.1).pos
  have hd : Odd d := Nat.coprime_two_left.mp (Nat.coprime_prod_right_iff.mpr fun p hp ↦ by
    obtain ⟨_, hpp, hp2⟩ := Finset.mem_filter.mp hp
    apply (hpp.coprime_iff_not_dvd.mpr ?_).symm
    exact fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h))
  let A := israelConcat a j
  have hA := concat_odd hj a
  obtain ⟨k, hk, hka, hjk, hm⟩ := late_residue hj (hA.mul hd) a B
  have hlarge := concat_strict j hka
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hlarge.le).mp hm.symm
  change israelConcat k j - A = A * d * t at ht
  change A < israelConcat k j at hlarge
  have hkt : israelConcat k j = A * d * t + A := by omega
  have htpos : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    rw [hz, mul_zero, zero_add] at hkt
    exact hlarge.ne hkt.symm
  let q := d * t + 1
  have hq : 1 < q := Nat.add_lt_add_right (Nat.mul_pos hdpos htpos) 1
  have hfact : israelConcat k j = A * q := by
    rw [hkt]
    dsimp [q]
    ring
  refine ⟨k, q, hk, hjk, hq, hfact, ?_⟩
  intro p hp hpp hdq
  by_cases hp2 : p = 2
  · subst p
    have he : 2 ∣ israelConcat k j := hfact ▸ dvd_mul_of_dvd_right hdq A
    exact ((concat_odd hj k).coprime_two_left |> Nat.prime_two.coprime_iff_not_dvd.mp) he
  · have hpd : p ∣ d := Finset.dvd_prod_of_mem (fun x ↦ x)
      (Finset.mem_filter.mpr ⟨hp, hpp, hp2⟩)
    exact hpp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpd t)).mp hdq)

/-- Every positive fixed column has arbitrarily large prime divisors even
among arbitrarily late rows with exponent congruent to one modulo the column. -/
theorem unbounded_column_prime_divisors {j : ℕ} (hj : 0 < j) (K D : ℕ) :
    ∃ k p : ℕ, K < k ∧ k.Coprime j ∧ D < p ∧ p.Prime ∧ p ∣ israelConcat k j := by
  obtain ⟨k, q, hk, hjk, hq, hconcat, havoid⟩ :=
    late_quotient_avoids hj 1 K (Finset.range (D + 1))
  have hprime : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hd := Nat.minFac_dvd q
  have hp : D < q.minFac := by
    by_contra! h
    exact havoid q.minFac (Finset.mem_range.mpr (by omega)) hprime hd
  have hkpos : 1 ≤ k := by omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hkpos).mp hjk.symm
  have hkform : k = 1 + j * t := by omega
  have hcop : k.Coprime j := by
    rw [hkform, Nat.coprime_add_mul_left_left]
    exact Nat.coprime_one_left _
  exact ⟨k, q.minFac, hk, hcop, hp, hprime, hconcat ▸ dvd_mul_of_dvd_right hd _⟩

end IsraelColumn

#print axioms IsraelColumn.late_residue
#print axioms IsraelColumn.late_quotient_avoids
#print axioms IsraelColumn.unbounded_column_prime_divisors
