-- Prove2me | Theorems.hex_12.hex_f5.Thm_P07EffectiveEightRankFortyFour
-- name    : P07EffectiveEightRankFortyFour
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-05T16:23:47.871351+00:00
-- url     : https://prove2.me/theorems/12f57441-455c-5183-a303-0a1336b2dad5
-- title:
--   An effective eight-variable quartic with multiplication rank 44
-- statement:
--   Let $A=\mathbb F_2[x_0,\ldots,x_7]/(x_0^2,\ldots,x_7^2)$ and take
--   $$f=x_0x_2x_3x_4+ x_1x_2x_3x_6+ x_0x_2x_5x_6+ x_0x_1x_3x_7+ x_2x_3x_5x_7+ x_0x_4x_5x_7+ x_1x_4x_6x_7.$$
--   Multiplication by $f$ on $A$ has rank $44$. Its complementary dual quartic is
--   $$g=y_0y_2y_3y_5+ y_1y_2y_3y_6+ y_0y_1y_4y_6+ y_2y_4y_5y_6+ y_1y_3y_4y_7+ y_0y_4y_5y_7+ y_1y_5y_6y_7,$$
--   and contraction $v\mapsto\iota_v g$ has rank $8$. The formal statement also identifies all matrix coefficients in the squarefree basis. This is one explicit effective-eight-dimensional witness, not the full rank-spectrum theorem and not an Extended Frege lower bound.
--
--   **Formalization note.** The Lean doc comment for `witness44Terms` incorrectly says “three monomials” and “recorded”: this newly constructed witness has 7 monomials, as listed in the definition. The formal definition and proof are unchanged.
-- source:
--   New explicit witness independently generated for the P07 rank-spectrum study; background research event P07:v3:20261205T101030Z:01: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/55b857393d824260103951db0b236d1596ca9504/research-archive/math-seats/live/2026-12-05/P07-20261205T101030Z.jsonl

import Definitions.hex_ac.hex_3e.Def_P07Effective8Rank44

theorem P07EffectiveEightRankFortyFour :
  (∀ i j : Fin 256, P07FullWitness44.multiplicationMatrix i j =
      (if Nat.land j.val 29 = 0 ∧ Nat.lor j.val 29 = i.val then 1 else 0) +
      (if Nat.land j.val 78 = 0 ∧ Nat.lor j.val 78 = i.val then 1 else 0) +
      (if Nat.land j.val 101 = 0 ∧ Nat.lor j.val 101 = i.val then 1 else 0) +
      (if Nat.land j.val 139 = 0 ∧ Nat.lor j.val 139 = i.val then 1 else 0) +
      (if Nat.land j.val 172 = 0 ∧ Nat.lor j.val 172 = i.val then 1 else 0) +
      (if Nat.land j.val 177 = 0 ∧ Nat.lor j.val 177 = i.val then 1 else 0) +
      (if Nat.land j.val 210 = 0 ∧ Nat.lor j.val 210 = i.val then 1 else 0)) ∧
  P07FullWitness44.multiplicationMatrix.rank = 44 ∧
  Module.finrank (ZMod 2) (LinearMap.range P07Witnesses44.witness44ContractionLinear) = 8 := by sorry
