-- Prove2me | Theorems.hex_1e.hex_12.Thm_GlobalTheory_OneFunctional_RowWeights_bigPar_pairwise
-- name    : GlobalTheory.OneFunctional.RowWeights.bigPar_pairwise
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:06:48.025157+00:00
-- url     : https://prove2.me/theorems/1e12cd08-0363-5d65-98a1-6ece0ecab39c
-- title:
--   Row Weights: big Par pairwise
-- statement:
--   The Row Weights construction uses the big Par pairwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L122-L135

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadRowWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.RowWeights
variable {S : Sizes}

theorem GlobalTheory.OneFunctional.RowWeights.bigPar_pairwise (Q : Entries S) (hQ : Q.Good) : Q.bigPar.Pairwise (· > ·) := by sorry
