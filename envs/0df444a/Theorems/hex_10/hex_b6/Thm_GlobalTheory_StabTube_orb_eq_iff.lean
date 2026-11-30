-- Prove2me | Theorems.hex_10.hex_b6.Thm_GlobalTheory_StabTube_orb_eq_iff
-- name    : GlobalTheory.StabTube.orb_eq_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:13:12.518183+00:00
-- url     : https://prove2.me/theorems/10b69dbb-4beb-5821-9080-5b0620b8e2d5
-- title:
--   Stab Tube: orb eq iff
-- statement:
--   The Stab Tube construction uses the orb eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTubeGaugeMassAsymptotic.lean#L389-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTubeGaugeMassAsymptotic.lean#L389-L404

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

theorem GlobalTheory.StabTube.orb_eq_iff {T' : ℝ} (hT : 0 < T') {g g' : Mat k r} (hg : g ∈ UWb k r) (hg' : g' ∈ UWb k r) :
    opCo k r (g *ᵥ opBase k r T') = opCo k r (g' *ᵥ opBase k r T') ↔ g *ᵥ wLast k r = g' *ᵥ wLast k r := by sorry
