-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.ThetaBound.gauss_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:08:43.026024+00:00
-- url     : https://prove2.me/submissions/e9c535b6-6174-498a-9d34-ba9fd02c1c46

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount
import Theorems.hex_ed.hex_9c.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_norm_gauss
import Theorems.hex_ab.hex_2e.Thm_GlobalTheory_CompanionTheory_SW_Core_ThetaBound_sq_norm_le_sum
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.Core.ThetaBound
theorem _root_.solution (B : Matrix ι ι F) (ρ : InfinitePlace F → (F →+* ℝ))
    (P : InfinitePlace F → Matrix ι ι ℝ) (τ : InfinitePlace F → ℂ) {c t' : ℝ} (hc : 0 < c)
    (ht' : 0 < t') (hlow : ∀ w, ∀ y : ι → ℝ, c * ‖y‖ ^ 2 ≤ y ⬝ᵥ (P w *ᵥ y))
    (hτ : ∀ w, t' ≤ (τ w).im) (x : InfinitePlace F → ι → ℝ) :
    ‖gauss B ρ P τ x‖ ≤ Real.exp (-(Real.pi * c * t' * ‖x‖ ^ 2)) := by
  rw [norm_gauss, Real.exp_le_exp, neg_le_neg_iff]
  have h1 : t' * c * ∑ w, ‖x w‖ ^ 2 ≤ ∑ w, (τ w).im * (x w ⬝ᵥ (P w *ᵥ x w)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    calc t' * c * ‖x w‖ ^ 2 = t' * (c * ‖x w‖ ^ 2) := by ring
      _ ≤ (τ w).im * (x w ⬝ᵥ (P w *ᵥ x w)) :=
        mul_le_mul (hτ w) (hlow w _) (by positivity) (ht'.le.trans (hτ w))
  have h2 : t' * c * ‖x‖ ^ 2 ≤ t' * c * ∑ w, ‖x w‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_norm_le_sum x) (by positivity)
  calc Real.pi * c * t' * ‖x‖ ^ 2 = Real.pi * (t' * c * ‖x‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) Real.pi_pos.le
end GlobalTheory.CompanionTheory.SW.Core.ThetaBound
