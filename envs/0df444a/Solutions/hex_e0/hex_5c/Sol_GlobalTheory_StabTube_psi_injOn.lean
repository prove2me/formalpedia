-- Prove2me | solution 1 for GlobalTheory.StabTube.psi_injOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:18.330929+00:00
-- url     : https://prove2.me/submissions/1dbb7c9a-4c5f-470b-959c-540b5f5ac8e5

import Mathlib
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_21.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushE
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_a7.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PhiDiff
import Definitions.hex_db.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PolarDec
import Definitions.hex_6b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TBallMeas
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_3e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTubeGaugeMassAsymptotic
import Theorems.hex_79.hex_2c.Thm_PI_RhsWLim_W_DL_det
import Theorems.hex_78.hex_9a.Thm_PI_RhsWLim_W_phiT_strict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open PI.RhsWLim PI.RhsWLim.W
open GlobalTheory GlobalTheory.StabTube
variable {k r : ℕ}
namespace GlobalTheory.StabTube
theorem _root_.solution {T' : ℝ} (hT : 0 < T') : ∃ ε > 0, Set.InjOn (psiE k r T') (Metric.ball 0 ε) := by
  have hd : (DL k T').det ≠ 0 := by rw [DL_det T' hT]; positivity
  have h : HasStrictFDerivAt (phiT k r T') ((DL k T').toContinuousLinearEquivOfDetNeZero hd : TrE k →L[ℝ] TrE k) 0 :=
    phiT_strict T' hT
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff_ball.1 h.eventually_left_inverse
  refine ⟨ε, hε, fun x hx y hy e => ?_⟩
  rw [← H x hx, ← H y hy, phiT, phiT, e]
end GlobalTheory.StabTube
