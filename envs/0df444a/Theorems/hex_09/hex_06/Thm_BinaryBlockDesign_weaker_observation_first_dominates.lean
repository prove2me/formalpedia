-- Prove2me | Theorems.hex_09.hex_06.Thm_BinaryBlockDesign_weaker_observation_first_dominates
-- name    : BinaryBlockDesign.weaker_observation_first_dominates
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-02T15:16:31.267845+00:00
-- url     : https://prove2.me/theorems/0906fbb7-9f38-5c1f-8e20-b9e191fab440
-- title:
--   Weaker first dominates for two adaptive symmetric binary observations on two independent blocks
-- statement:
--   For two independent binary blocks with prior majority probabilities 1/2 ≤ p ≤ q ≤ 1, and two conditionally independent symmetric observations of reliabilities 1/2 ≤ a ≤ b ≤ 1, maximize the expected number of correct terminal MAP decisions. Choose the first block freely and the second block after seeing the first outcome. Using reliability a first has optimum at least as high as using b first. The formal expression is the full two-step Bellman value from the unnormalized joint masses for each sign; repeated and separate measurements are both allowed.
-- source:
--   Two-block symmetric Bayesian observation design, 28 November 2026.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

theorem BinaryBlockDesign.weaker_observation_first_dominates :
  ∀ (p q a b : ℝ), 1/2 ≤ p → p ≤ q → q ≤ 1 → 1/2 ≤ a → a ≤ b → b ≤ 1 →
    let one := fun (h k y : ℝ) => max (h*y) (k*(1-y)) + max (h*(1-y)) (k*y)
    let branch := fun (h k u y : ℝ) => max (one h k y + (h+k)*u) (max h k + (h+k)*one u (1-u) y)
    let value := fun (t u x y : ℝ) => branch (t*x) ((1-t)*(1-x)) u y + branch (t*(1-x)) ((1-t)*x) u y
    max (value p q b a) (value q p b a) ≤ max (value p q a b) (value q p a b) := by sorry
