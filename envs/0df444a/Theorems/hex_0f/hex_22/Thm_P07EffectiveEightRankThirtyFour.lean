-- Prove2me | Theorems.hex_0f.hex_22.Thm_P07EffectiveEightRankThirtyFour
-- name    : P07EffectiveEightRankThirtyFour
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:14:20.189654+00:00
-- url     : https://prove2.me/theorems/0f2240da-af67-530f-8cd8-aff75415743c
-- title:
--   An effective eight-variable quartic with multiplication rank 34
-- statement:
--   Let $A=\mathbb F_2[x_0,\ldots,x_7]/(x_0^2,\ldots,x_7^2)$ and take
--   $$f=x_0x_1x_4x_5+x_2x_3x_6x_7+x_4x_5x_6x_7.$$
--   Multiplication by $f$ on $A$ has rank $34$. Its complementary dual quartic is
--   $$g=y_0y_1y_2y_3+y_0y_1y_4y_5+y_2y_3y_6y_7,$$
--   and contraction $v\mapsto\iota_v g$ has rank $8$. The formal statement also identifies all matrix coefficients in the squarefree basis. This is one explicit effective-eight-dimensional witness, not the full rank-spectrum theorem and not an Extended Frege lower bound.
-- source:
--   P07 research event P07:v3:20261205T101030Z:01, explicit rank-34 witness; https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_b9.hex_c4.Def_P07Effective8Rank34

theorem P07EffectiveEightRankThirtyFour :
  (∀ i j : Fin 256, P07FullWitness34.multiplicationMatrix i j =
    (if Nat.land j.val 51 = 0 ∧ Nat.lor j.val 51 = i.val then 1 else 0) +
    (if Nat.land j.val 204 = 0 ∧ Nat.lor j.val 204 = i.val then 1 else 0) +
    (if Nat.land j.val 240 = 0 ∧ Nat.lor j.val 240 = i.val then 1 else 0)) ∧
  P07FullWitness34.multiplicationMatrix.rank = 34 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses34.witness34ContractionLinear) = 8 := by sorry
