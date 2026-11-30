-- Prove2me | Theorems.hex_17.hex_d9.Thm_GlobalTheory_Dec_BoundedDistance_countRat
-- name    : GlobalTheory.Dec.BoundedDistance.countRat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:42:55.185631+00:00
-- url     : https://prove2.me/theorems/17d91d66-87b9-5b6f-824c-99a8496e7bd1
-- title:
--   Bounded Distance: count Rat
-- statement:
--   The Bounded Distance construction uses the count Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountRationalElementsBoundedDistance.lean#L34-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountRationalElementsBoundedDistance.lean#L34-L50

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_38.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizePos
import Definitions.hex_b4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountRationalElementsBoundedDistance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.BoundedDistance

theorem GlobalTheory.Dec.BoundedDistance.countRat : CountRat := by sorry
