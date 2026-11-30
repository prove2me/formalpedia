-- Prove2me | Theorems.hex_06.hex_c0.Thm_RMT_finset_card_le_seventeen_pow_of_card_le_euclideanBall_coveringNumber
-- name    : RMT.finset_card_le_seventeen_pow_of_card_le_euclideanBall_coveringNumber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:29:06.285517+00:00
-- url     : https://prove2.me/theorems/06c0073a-44ec-591f-bfd4-a6095434e9ef
-- title:
--   RMT: finset card le seventeen pow of card le euclidean Ball covering Number
-- statement:
--   The RMT construction uses the finset card le seventeen pow of card le euclidean Ball covering Number property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L609-L643
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Basic.lean#L609-L643

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]

theorem RMT.finset_card_le_seventeen_pow_of_card_le_euclideanBall_coveringNumber {d : ℕ}
    (hd : 0 < d) {t : Finset (EuclideanSpace ℝ (Fin d))}
    (ht :
      (t.card : WithTop ℕ) ≤
        coveringNumber (1 / 8) (euclideanBall 1 : Set (EuclideanSpace ℝ (Fin d)))) :
    (t.card : ℝ) ≤ 17 ^ d := by sorry
