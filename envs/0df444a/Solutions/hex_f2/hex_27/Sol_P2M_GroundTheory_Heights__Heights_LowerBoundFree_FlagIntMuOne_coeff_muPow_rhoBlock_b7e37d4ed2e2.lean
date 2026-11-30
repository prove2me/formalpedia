-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_coeff_muPow_rhoBlock_b7e37d4ed2e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:26:33.056096+00:00
-- url     : https://prove2.me/submissions/dd36cef0-aa82-4820-8aa5-785beda5e356

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
import Definitions.hex_61.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneCoeff
import Theorems.hex_7e.hex_80.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_muPoly_eq_sum_a760038ca04c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
theorem _root_.solution (j m : ℕ) (σ : Equiv.Perm (Fin (j + m))) :
    coeff (rhoPerm (j + m) σ)
        (muPoly Unit (j + m) j ^ (j * m) * monomial (rhoBlock Unit (j + m) j) 1) =
      ((j * m).factorial : ℚ) * ∏ i, flagMat j m i (σ i) := by
  set d := rhoPerm (j + m) σ with hd
  set s := rhoBlock Unit (j + m) j with hs
  have hdv : ∀ i : Fin (j + m), d ((), i) = j + m - 1 - (σ i : ℕ) := fun i => rfl
  have hsv : ∀ i : Fin (j + m), s ((), i) = if (i : ℕ) < j then j - 1 - (i : ℕ) else j + m - 1 - (i : ℕ) :=
    fun i => rfl

  have hpt : ∀ i : Fin (j + m), flagMat j m i (σ i) =
      if s ((), i) ≤ d ((), i) ∧ ((i : ℕ) < j → d ((), i) - s ((), i) = 0)
      then (((d ((), i) - s ((), i)).factorial : ℚ))⁻¹ else 0 := by
    intro i
    have hi := i.isLt
    have hσ := (σ i).isLt
    simp only [flagMat, Matrix.of_apply, hdv, hsv]
    by_cases hij : (i : ℕ) < j
    · simp only [hij, if_true, forall_const]
      by_cases h : (σ i : ℕ) = m + i
      · rw [if_pos h, if_pos (by omega), show j + m - 1 - (σ i : ℕ) - (j - 1 - i) = 0 by omega]
        simp
      · rw [if_neg h, if_neg (by omega)]
    · simp only [hij, if_false, false_implies, and_true]
      by_cases h : (σ i : ℕ) ≤ i
      · rw [if_pos h, if_pos (by omega), show j + m - 1 - (σ i : ℕ) - (j + m - 1 - i) = i - σ i by omega]
      · rw [if_neg h, if_neg (by omega)]
  rw [coeff_mul_monomial', muPoly_eq_sum, coeff_linearCombination_X_pow_of_fintype]
  by_cases hall : ∀ i : Fin (j + m), s ((), i) ≤ d ((), i) ∧ ((i : ℕ) < j → d ((), i) - s ((), i) = 0)
  · have hle : s ≤ d := by
      intro p
      obtain ⟨⟨⟩, i⟩ := p
      exact (hall i).1
    have hev : ∀ i : Fin (j + m), ((d - s) ((), i) : ℤ) = (i : ℤ) - (σ i : ℤ) + (if (i : ℕ) < j then (m : ℤ) else 0) := by
      intro i
      have hi := i.isLt
      have hσ := (σ i).isLt
      have := hall i
      rw [Finsupp.tsub_apply, hdv, hsv] at *
      split_ifs at * with hij <;> omega
    have hsumN : ∑ i : Fin (j + m), (d - s) ((), i) = j * m := by
      have hz : ((∑ i : Fin (j + m), (d - s) ((), i) : ℕ) : ℤ) = ((j * m : ℕ) : ℤ) := by
        have hσsum : ∑ i : Fin (j + m), ((σ i : ℕ) : ℤ) = ∑ i : Fin (j + m), ((i : ℕ) : ℤ) :=
          Equiv.sum_comp σ (fun i => ((i : ℕ) : ℤ))
        rw [Nat.cast_sum, Finset.sum_congr rfl (fun i _ => hev i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
          hσsum, sub_self, zero_add, Fin.sum_univ_add]
        simp
      exact_mod_cast hz
    have hsum : (d - s).sum (fun _ k => k) = j * m := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simpa using hsumN
    have hprod : ((d - s).prod fun r k => (if (r.2 : ℕ) < j then (0 : ℚ) else 1) ^ k) = 1 := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine Finset.prod_eq_one fun p _ => ?_
      obtain ⟨⟨⟩, i⟩ := p
      by_cases hij : (i : ℕ) < j
      · simp only [Finsupp.tsub_apply]
        rw [(hall i).2 hij, pow_zero]
      · simp [hij]
    have hmult : (((d - s).multinomial : ℕ) : ℚ) =
        ((j * m).factorial : ℚ) / ∏ i : Fin (j + m), (((d - s) ((), i)).factorial : ℚ) := by
      have h := Nat.multinomial_spec (Finset.univ : Finset (Unit × Fin (j + m))) (DFunLike.coe (d - s))
      rw [← Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)] at h
      rw [Fintype.sum_prod_type, Fintype.prod_prod_type] at h
      simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton, PUnit.default_eq_unit] at h
      rw [hsumN] at h
      have hP : (∏ i : Fin (j + m), (((d - s) ((), i)).factorial : ℚ)) ≠ 0 :=
        prod_ne_zero_iff.mpr fun i _ => by positivity
      rw [eq_div_iff hP, mul_comm]
      exact_mod_cast h
    rw [if_pos hle, if_pos hsum, hprod, mul_one, mul_one, hmult, div_eq_mul_inv, ← prod_inv_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hpt, if_pos (hall i), Finsupp.tsub_apply]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hpt, if_neg (by tauto)]), mul_zero]
    split_ifs with hle hsum
    · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_one]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ((), i)) ?_)
      obtain ⟨hij, hne⟩ := hi (hle ((), i))
      simp [hij, Finsupp.tsub_apply, hne]
    · simp
    · simp
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
