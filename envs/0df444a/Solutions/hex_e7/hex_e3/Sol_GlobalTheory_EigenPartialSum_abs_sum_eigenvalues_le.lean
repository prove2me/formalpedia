-- Prove2me | solution 1 for GlobalTheory.EigenPartialSum.abs_sum_eigenvalues_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:17:43.031627+00:00
-- url     : https://prove2.me/submissions/d8d90f41-6c87-494e-b076-7c07f8933d9c

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AbsSumEigenvaluesNoncompactPartLe
import Theorems.hex_bf.hex_c9.Thm_GlobalTheory_EigenPartialSum_rank_le_two_mul
import Theorems.hex_af.hex_a1.Thm_GlobalTheory_EigenPartialSum_sum_sq_eigenvalues
import Theorems.hex_3d.hex_be.Thm_GlobalTheory_EigenPartialSum_apply_eq_zero_of_inP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open GlobalTheory GlobalTheory.EigenPartialSum
private theorem max_a3b_eigen_sum_rank_bound {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : Y.IsHermitian) (K : ℕ) (hr : Y.rank ≤ K) (J : Finset (Fin n)) :
    |∑ j ∈ J, hY.eigenvalues j| ≤
      Real.sqrt (K : ℝ) * Real.sqrt (∑ j, hY.eigenvalues j ^ 2) := by
  classical
  let T := J.filter (fun j => hY.eigenvalues j ≠ 0)
  have hsum : (∑ j ∈ T, hY.eigenvalues j) = ∑ j ∈ J, hY.eigenvalues j := by
    exact Finset.sum_filter_ne_zero (f := hY.eigenvalues) J
  have hcard : T.card ≤ K := by
    have hsub : T ⊆ univ.filter (fun j => hY.eigenvalues j ≠ 0) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    have hcount : (univ.filter (fun j => hY.eigenvalues j ≠ 0)).card = Y.rank := by
      simpa only [Fintype.card_subtype] using hY.rank_eq_card_non_zero_eigs.symm
    exact (Finset.card_le_card hsub).trans (hcount ▸ hr)
  have hcardR : (T.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcard
  have hsq : (∑ j ∈ T, hY.eigenvalues j ^ 2) ≤ ∑ j, hY.eigenvalues j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun j _ _ => sq_nonneg _)
  calc
    |∑ j ∈ J, hY.eigenvalues j| = |∑ j ∈ T, hY.eigenvalues j| := congrArg abs hsum.symm
    _ ≤ ∑ j ∈ T, |hY.eigenvalues j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ Real.sqrt (T.card : ℝ) * Real.sqrt (∑ j ∈ T, hY.eigenvalues j ^ 2) := by
      simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, sq_abs]
        using Real.sum_mul_le_sqrt_mul_sqrt T (fun _ => (1 : ℝ))
          (fun j => |hY.eigenvalues j|)
    _ ≤ Real.sqrt (K : ℝ) * Real.sqrt (∑ j, hY.eigenvalues j ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hcardR) (Real.sqrt_le_sqrt hsq)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)


theorem solution : ∀ (n : ℕ) (ε : Fin n → Bool) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hY : Y.IsHermitian), inP ε Y → ∀ J : Finset (Fin n), |∑ j ∈ J, hY.eigenvalues j| ≤
      Real.sqrt (2 * ((min (univ.filter fun a => ε a = true).card
        (univ.filter fun a => ε a = false).card : ℕ) : ℝ)) * Real.sqrt (hs Y) := by
  intro n ε Y hY hP J
  classical
  have h0 : ∀ a b, ε a = ε b → Y a b = 0 := apply_eq_zero_of_inP hP
  have hr : Y.rank ≤ 2 * min (univ.filter fun a => ε a = true).card
      (univ.filter fun a => ε a = false).card := by
    rw [mul_min]
    exact le_min (rank_le_two_mul ε Y h0 true) (rank_le_two_mul ε Y h0 false)
  have h := max_a3b_eigen_sum_rank_bound Y hY _ hr J
  simpa only [sum_sq_eigenvalues, Nat.cast_mul, Nat.cast_ofNat] using h

#print axioms solution
