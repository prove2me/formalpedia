-- Prove2me | solution 1 for CompanionTheory.Lime.T3.near_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:00:53.536559+00:00
-- url     : https://prove2.me/submissions/13d52613-3825-43aa-b0da-ac0091ea9652

import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_ab.hex_b4.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG
import Theorems.hex_f7.hex_e6.Thm_Formalism_REAL_frobenius_eq_norm_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Formalism.REAL
open scoped ENNReal
noncomputable section
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open scoped Matrix.Norms.Frobenius
namespace CompanionTheory.Lime.T3
theorem _root_.solution {n : ℕ} {k u v : Matrix (Fin n) (Fin n) ℂ} {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2)
    (hu : hs (u - 1) ≤ t ^ 2) (hv : hs (v - 1) ≤ t ^ 2) (h : k * u = v) : hs (k - 1) ≤ (4 * t) ^ 2 := by
  rw [frobenius_eq_norm_sq] at hu hv ⊢
  have hu' : ‖u - 1‖ ≤ t := (pow_le_pow_iff_left₀ (norm_nonneg _) ht0 two_ne_zero).1 hu
  have hv' : ‖v - 1‖ ≤ t := (pow_le_pow_iff_left₀ (norm_nonneg _) ht0 two_ne_zero).1 hv
  have e : k - 1 = (v - 1) - (k - 1) * (u - 1) - (u - 1) := by rw [← h]; noncomm_ring
  have h1 : ‖k - 1‖ ≤ ‖v - 1‖ + ‖k - 1‖ * ‖u - 1‖ + ‖u - 1‖ := by
    calc ‖k - 1‖ = ‖(v - 1) - (k - 1) * (u - 1) - (u - 1)‖ := by rw [← e]
      _ ≤ ‖(v - 1) - (k - 1) * (u - 1)‖ + ‖u - 1‖ := norm_sub_le _ _
      _ ≤ ‖v - 1‖ + ‖(k - 1) * (u - 1)‖ + ‖u - 1‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by gcongr; exact Matrix.frobenius_norm_mul _ _
  have h2 : ‖k - 1‖ * ‖u - 1‖ ≤ ‖k - 1‖ * (1 / 2) := mul_le_mul_of_nonneg_left (hu'.trans ht) (norm_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
end CompanionTheory.Lime.T3
