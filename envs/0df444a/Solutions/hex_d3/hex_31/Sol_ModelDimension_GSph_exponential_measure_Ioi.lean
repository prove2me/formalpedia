-- Prove2me | solution 1 for ModelDimension.GSph.exponential_measure_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:41.467026+00:00
-- url     : https://prove2.me/submissions/f0eb2473-06a1-4cad-9fea-1f8b2aab92bd

import Mathlib
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_9c.hex_50.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GaussianSphereMeanIntegral
import Theorems.hex_69.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_le_a7eb9c4124de


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.GSph
noncomputable section
variable {n e : ℕ}
namespace ModelDimension.GSph
theorem _root_.solution {t : ℝ} (ht : 0 ≤ t) : ex1 (Set.Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  rw [ex1, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.Ioi_inter_Ioi, sup_eq_left.2 ht,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi t)
      (ae_of_all _ fun x => (Real.exp_pos _).le), integral_exp_neg_Ioi]
end ModelDimension.GSph
