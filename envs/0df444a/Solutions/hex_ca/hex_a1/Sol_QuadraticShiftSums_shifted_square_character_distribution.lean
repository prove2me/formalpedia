-- Prove2me | solution 1 for QuadraticShiftSums.shifted_square_character_distribution
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T13:14:34.516049+00:00
-- url     : https://prove2.me/submissions/255a4189-bc4a-4969-ace2-1b58140de3c0

import Mathlib

open scoped BigOperators

namespace QuadraticShiftSums

variable {K : Type*} [Field K]

private def hyperbolaEquiv (d : K) (hd : d ≠ 0) (h2 : (2 : K) ≠ 0) :
    {xy : K × K // xy.2 ^ 2 = xy.1 ^ 2 - d} ≃ {u : K // u ≠ 0} where
  toFun xy := ⟨xy.1.1 - xy.1.2, by
    intro h
    have hprod : (xy.1.1 - xy.1.2) * (xy.1.1 + xy.1.2) = d := by
      linear_combination -xy.2
    rw [h, zero_mul] at hprod
    exact hd hprod.symm⟩
  invFun u := ⟨((u.val + d / u.val) / 2, (d / u.val - u.val) / 2), by
    field_simp [u.property, h2]
    ring⟩
  left_inv xy := by
    apply Subtype.ext
    have hu : xy.1.1 - xy.1.2 ≠ 0 := by
      intro h
      have hprod : (xy.1.1 - xy.1.2) * (xy.1.1 + xy.1.2) = d := by
        linear_combination -xy.2
      rw [h, zero_mul] at hprod
      exact hd hprod.symm
    have hv : d / (xy.1.1 - xy.1.2) = xy.1.1 + xy.1.2 := by
      apply (div_eq_iff hu).mpr
      linear_combination xy.2
    change ((xy.1.1 - xy.1.2 + d / (xy.1.1 - xy.1.2)) / 2,
      (d / (xy.1.1 - xy.1.2) - (xy.1.1 - xy.1.2)) / 2) = xy.1
    rw [hv]
    apply Prod.ext <;> dsimp <;> field_simp <;> ring
  right_inv u := by
    apply Subtype.ext
    change (u.val + d / u.val) / 2 - (d / u.val - u.val) / 2 = u.val
    field_simp [h2, u.property]
    ring

/-- The shifted square has exactly one more nonsquare value than nonzero square values. -/
private theorem sum_quadraticChar_sub_nonzero [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (d : K) (hd : d ≠ 0) :
    (∑ x : K, quadraticChar K (x ^ 2 - d)) = -1 := by
  have h2 : (2 : K) ≠ 0 := fun h =>
    hK (((Nat.dvd_prime Nat.prime_two).mp (ringChar.dvd h)).resolve_left CharP.ringChar_ne_one)
  let e := (hyperbolaEquiv d hd h2).symm.trans
    (Equiv.subtypeProdEquivSigmaSubtype fun x y : K => y ^ 2 = x ^ 2 - d)
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sigma, ← Fintype.card_congr (unitsEquivNeZero (G₀ := K)),
    ← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card] at hcard
  have hcast := congrArg (fun n : ℕ => (n : ℤ)) hcard
  simp only [Nat.cast_sum, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hcast
  have hf (x : K) :
      (Fintype.card {y : K // y ^ 2 = x ^ 2 - d} : ℤ) = quadraticChar K (x ^ 2 - d) + 1 := by
    change (Fintype.card ↥({y : K | y ^ 2 = x ^ 2 - d} : Set K) : ℤ) = _
    rw [← Set.Finite.card_toFinset (Set.toFinite _)]
    simpa using quadraticChar_card_sqrts hK (x ^ 2 - d)
  simp_rw [hf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcast
  linarith

/-- The complete distribution of quadratic character values on a nonzero shifted square. -/
private theorem shifted_square_character_distribution {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (d : K) (hd : d ≠ 0) :
    let χ : K → ℤ := fun x => quadraticChar K (x ^ 2 - d)
    let count : ℤ → ℤ := fun j => ((Finset.univ.filter fun x => χ x = j).card : ℤ)
    (∑ x : K, χ x) = -1 ∧
    count 0 = quadraticChar K d + 1 ∧
    2 * count 1 = (Fintype.card K : ℤ) - count 0 - 1 ∧
    2 * count (-1) = (Fintype.card K : ℤ) - count 0 + 1 := by
  dsimp only
  let χ : K → ℤ := fun x => quadraticChar K (x ^ 2 - d)
  let count : ℤ → ℤ := fun j => ((Finset.univ.filter fun x => χ x = j).card : ℤ)
  change (∑ x : K, χ x) = -1 ∧ count 0 = quadraticChar K d + 1 ∧
    2 * count 1 = (Fintype.card K : ℤ) - count 0 - 1 ∧
    2 * count (-1) = (Fintype.card K : ℤ) - count 0 + 1
  have hsum := sum_quadraticChar_sub_nonzero hK d hd
  have hzero : count 0 = quadraticChar K d + 1 := by
    have hfilter : Finset.univ.filter (fun x : K => χ x = 0) =
        {x : K | x ^ 2 = d}.toFinset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        Set.mem_ofPred_eq, χ, quadraticChar_eq_zero_iff, sub_eq_zero]
    change ((Finset.univ.filter fun x : K => χ x = 0).card : ℤ) = _
    rw [hfilter]
    exact quadraticChar_card_sqrts hK d
  let indicator (j : ℤ) (x : K) : ℤ := if χ x = j then 1 else 0
  have hcount (j : ℤ) : (∑ x : K, indicator j x) = count j := Finset.sum_boole _ _
  have hcases (x : K) : χ x = 0 ∨ χ x = 1 ∨ χ x = -1 := quadraticChar_isQuadratic K _
  have hpartition := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun x (_ : x ∈ (Finset.univ : Finset K)) => show
      indicator 0 x + indicator 1 x + indicator (-1) x = (1 : ℤ) by
      rcases hcases x with h | h | h <;> norm_num [indicator, h])
  have hsigned := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun x (_ : x ∈ (Finset.univ : Finset K)) => show
      indicator 1 x - indicator (-1) x = χ x by
      rcases hcases x with h | h | h <;> norm_num [indicator, h])
  simp only [Finset.sum_add_distrib, hcount, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hpartition
  simp only [Finset.sum_sub_distrib, hcount] at hsigned
  change (∑ x : K, χ x) = -1 at hsum
  exact ⟨hsum, hzero, by linarith, by linarith⟩

end QuadraticShiftSums

theorem solution {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hK : ringChar K ≠ 2) (d : K) (hd : d ≠ 0) :
    let χ : K → ℤ := fun x => quadraticChar K (x ^ 2 - d)
    let count : ℤ → ℤ := fun j => ((Finset.univ.filter fun x => χ x = j).card : ℤ)
    (∑ x : K, χ x) = -1 ∧
    count 0 = quadraticChar K d + 1 ∧
    2 * count 1 = (Fintype.card K : ℤ) - count 0 - 1 ∧
    2 * count (-1) = (Fintype.card K : ℤ) - count 0 + 1 :=
  QuadraticShiftSums.shifted_square_character_distribution hK d hd
