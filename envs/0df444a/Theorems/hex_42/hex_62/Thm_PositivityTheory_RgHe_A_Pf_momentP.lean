-- Prove2me | Theorems.hex_42.hex_62.Thm_PositivityTheory_RgHe_A_Pf_momentP
-- name    : PositivityTheory.RgHe.A.Pf.momentP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:34:39.094433+00:00
-- url     : https://prove2.me/theorems/42626fcd-20d3-5647-9a1b-a7d436691b1f
-- title:
--   Pf: moment P
-- statement:
--   The Pf construction uses the moment P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/SchurEigenProjections/HolomorphicMoments/MomentHigherEstimateHolds.lean#L187-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/SchurEigenProjections/HolomorphicMoments/MomentHigherEstimateHolds.lean#L187-L189

import Definitions.hex_59.hex_5c.Def_Development_WeilBound_CoreStatements_BranchingTraces_FormTSingle
import Definitions.hex_08.hex_38.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ComatrixWordBound
import Definitions.hex_71.hex_7b.Def_Development_WeilBound_CoreStatements_BranchingTraces_CasimirDecomposition_UnitaryDecompositionExists
import Definitions.hex_e1.hex_b8.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_KFiniteWordBoundIndefUnitary
import Definitions.hex_35.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_BigProjP
import Definitions.hex_3d.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_HolomorphicMoments_MomentHigherEstimateHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.A PositivityTheory.RgHe.A.Pf

theorem PositivityTheory.RgHe.A.Pf.momentP : PositivityTheory.RgHe.A.MomentP := by sorry
