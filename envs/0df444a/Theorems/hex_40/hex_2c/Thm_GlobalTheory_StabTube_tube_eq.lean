-- Prove2me | Theorems.hex_40.hex_2c.Thm_GlobalTheory_StabTube_tube_eq
-- name    : GlobalTheory.StabTube.tube_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:10:42.446873+00:00
-- url     : https://prove2.me/theorems/402c38e5-4dc4-5444-9fc4-00f303fae6d6
-- title:
--   Stab Tube: tube eq
-- statement:
--   The Stab Tube construction uses the tube eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTubeGaugeMassAsymptotic.lean#L414-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTubeGaugeMassAsymptotic.lean#L414-L455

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

theorem GlobalTheory.StabTube.tube_eq {T' : ℝ} (hT : 0 < T') {νg νK : Measure (Mt k r)} (hk : 1 ≤ k) (hg : IsGaugeOn k r (UWb k r) νg)
    (hK : IsHaarOn (Kw k r) νK) {ρ : ℝ} (hi : Set.InjOn (psiE k r T') (Metric.ball 0 ρ)) :
    νK Set.univ * νg ((fun v => Matrix.of.symm (chart k r v)) '' Metric.ball 0 ρ) =
      νK (expBall (k := k) (r := r) (Kw k r) ρ) * νg (opOrb k r T' ⁻¹' opE k r T' ρ) := by sorry
