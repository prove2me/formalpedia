-- Prove2me | Theorems.hex_0f.hex_a1.Thm_ClassicalComplexWPT_evalL1PowerSeries_add
-- name    : ClassicalComplexWPT.evalL1PowerSeries_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:10:35.870374+00:00
-- url     : https://prove2.me/theorems/0fa17bdc-2566-5ac3-8c35-66386a10150d
-- title:
--   Classical Complex WPT: eval L1 Power Series add
-- statement:
--   The Classical Complex WPT construction uses the eval L1 Power Series add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/BochaoKong/classical-complex-wpt/blob/b4a7273fe5c9752753c52e10494097569089642d/ClassicalComplexWPT/PublicExistence.lean#L30-L34
-- source:
--   https://github.com/BochaoKong/classical-complex-wpt/blob/b4a7273fe5c9752753c52e10494097569089642d/ClassicalComplexWPT/PublicExistence.lean#L30-L34

import Definitions.hex_32.hex_d2.Def_ClassicalComplexWPT_PreparationSequences
import Definitions.hex_11.hex_b2.Def_ClassicalComplexWPT_WeightedEvaluation
import Definitions.hex_a3.hex_20.Def_ClassicalComplexWPT_L1PolynomialEvaluation
import Definitions.hex_d4.hex_0a.Def_ClassicalComplexWPT_WeightedGermEvaluation
import Definitions.hex_f7.hex_9c.Def_ClassicalComplexWPT_PublicExistence
set_option autoImplicit true
open Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
open ClassicalComplexWPT

theorem ClassicalComplexWPT.evalL1PowerSeries_add (a b : L1Sequence) (w : ℂ) :
    evalL1PowerSeries (a + b) w =
      evalL1PowerSeries a w + evalL1PowerSeries b w := by sorry
