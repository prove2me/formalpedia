-- Prove2me | Theorems.hex_19.hex_fe.Thm_GlobalTheory_Dec_locDec_of_decOp
-- name    : GlobalTheory.Dec.locDec_of_decOp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:21:07.849004+00:00
-- url     : https://prove2.me/theorems/19fedd3c-2ddb-5cfc-9a62-0f6614434839
-- title:
--   Dec: loc Dec of dec Op
-- statement:
--   The Dec construction uses the loc Dec of dec Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LocDecOfDecGap.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LocDecOfDecGap.lean#L11-L15

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_bc.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocDecOfDecGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.locDec_of_decOp (hD : DecOp) (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (h : ℝ) (hB : IsDSData B d)
    (hg : GapGe B h) (hh : ∀ v, 8 * (B.I.n : ℝ) * rkR (B.I.ε v) < h) : LocDec B h := by sorry
