-- Prove2me | Theorems.hex_0d.hex_bd.Thm_Loeffen2008_Bridges_compactNonnegativeC1Approx
-- name    : Loeffen2008.Bridges.compactNonnegativeC1Approx
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:51:42.657226+00:00
-- url     : https://prove2.me/theorems/0dbd1c94-cfc4-5de8-a98d-47acc7df661a
-- title:
--   Nonnegative compact smooth approximation in the C1 norm
-- statement:
--   Convolving a nonnegative compact C1 function with a nonnegative normalized smooth bump approximates the function and its first derivative uniformly with nonnegative compact smooth functions.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.compactNonnegativeC1Approx (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hn : ∀ t, 0 ≤ f t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      (∀ t, 0 ≤ g t) ∧ (∀ t, |g t-f t| ≤ ε) ∧
      (∀ t, |deriv g t-deriv f t| ≤ ε) := by sorry
