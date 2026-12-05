-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Ratio.ext_nondeep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:22:37.183892+00:00
-- url     : https://prove2.me/submissions/1dc1a60a-317f-42a8-b792-dbdbbada912d

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
import Theorems.hex_77.hex_9f.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_lower
import Theorems.hex_f5.hex_ba.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_of_lt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}
theorem solution (hc : 0 < c) (ht1 : 1 ≤ t₁) (ht : t ∈ cone r c) {j : ℕ} (hj : j < r)
    (hS : (⟨j, hj⟩ : Fin r) ∉ deep t₁ t) : ext t j ≤ t₁ / (min c 1) ^ r * ext t (j + 1) := by
  have hc' : 0 < min c 1 := lt_min hc one_pos
  have hp : 0 < (min c 1) ^ r := pow_pos hc' r
  have hp1 : (min c 1) ^ r ≤ 1 := pow_le_one₀ hc'.le (min_le_right _ _)
  have hlow := ext_lower hc ht (j + 1)
  have hR : t₁ ≤ t₁ / (min c 1) ^ r := by rw [le_div_iff₀ hp]; nlinarith
  simp only [deep, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall, not_lt] at hS
  rw [ext_of_lt t hj]
  by_cases h : t₁ < t ⟨j, hj⟩
  · obtain ⟨j', hj', hle⟩ := hS h
    have e : ext t (j + 1) = t j' := by
      rw [ext_of_lt t (show j + 1 < r by rw [← hj']; exact j'.isLt)]
      congr 1; ext; exact hj'.symm
    rw [e]
    calc t ⟨j, hj⟩ ≤ t₁ * t j' := hle
      _ ≤ _ := mul_le_mul_of_nonneg_right hR (ht.1 j').le
  · push_neg at h
    calc t ⟨j, hj⟩ ≤ t₁ := h
      _ = t₁ / (min c 1) ^ r * (min c 1) ^ r := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (div_nonneg (by linarith) hp.le)
