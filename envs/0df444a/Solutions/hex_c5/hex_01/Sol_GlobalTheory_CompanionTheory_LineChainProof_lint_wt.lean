-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.lint_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:03:33.058606+00:00
-- url     : https://prove2.me/submissions/fa51377b-42ff-4382-b2b0-21ec96118964

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Theorems.hex_2a.hex_93.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_nonneg
import Theorems.hex_36.hex_59.Thm_GlobalTheory_CompanionTheory_LineChainProof_enn_wt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof
namespace GlobalTheory.CompanionTheory.LineChainProof
theorem _root_.solution {S : ℝ} {u : ℝ → ℂ} (hi : IntegrableOn (wt S u) (Ioi 0)) :
    ∫⁻ t in Ioi (0 : ℝ), ‖u t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * S * t)) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), wt S u t) := by
  simp_rw [enn_wt]
  exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (wt_nonneg S u))).symm
end GlobalTheory.CompanionTheory.LineChainProof
