-- Prove2me | Theorems.hex_3d.hex_75.Thm_GlobalTheory_StabTube_tube_identity
-- name    : GlobalTheory.StabTube.tube_identity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:10:42.501589+00:00
-- url     : https://prove2.me/theorems/3d755592-cf84-546d-89a3-dd32a7f5c2bb
-- title:
--   Stab Tube: tube identity
-- statement:
--   The Stab Tube construction uses the tube identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTubeGaugeMassAsymptotic.lean#L21-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerTubeGaugeMassAsymptotic.lean#L21-L54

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

theorem GlobalTheory.StabTube.tube_identity (G K : Set (Mat k r)) (μ ν : Measure (Mt k r)) [SFinite μ] [SFinite ν]
    (hμ : μ {x | Matrix.of x ∉ G} = 0) (hν : ν {x | Matrix.of x ∉ K} = 0)
    (hR : ∀ p ∈ K, μ.map (rmulM p) = μ) (hL : ∀ s ∈ K, ν.map (lmulM s) = ν)
    {T B S : Set (Mt k r)} (hT : MeasurableSet T) (hB : MeasurableSet B) (hS : MeasurableSet S)
    (h1 : ∀ g : Mt k r, Matrix.of g ∈ G → g ∈ T → ∃ h0 ∈ K, ∀ h : Mt k r, Matrix.of h ∈ K →
      (lmulM (Matrix.of g) h ∈ B ↔ lmulM h0 h ∈ S))
    (h2 : ∀ g : Mt k r, Matrix.of g ∈ G → g ∉ T → ∀ h : Mt k r, Matrix.of h ∈ K → lmulM (Matrix.of g) h ∉ B) :
    ν Set.univ * μ B = ν S * μ T := by sorry
