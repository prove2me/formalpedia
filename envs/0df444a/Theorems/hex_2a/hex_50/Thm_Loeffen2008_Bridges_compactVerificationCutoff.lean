-- Prove2me | Theorems.hex_2a.hex_50.Thm_Loeffen2008_Bridges_compactVerificationCutoff
-- name    : Loeffen2008.Bridges.compactVerificationCutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:48:01.395629+00:00
-- url     : https://prove2.me/theorems/2a504fa0-cf89-51a5-b75d-29de0fdd705e
-- title:
--   Compact cutoff for a nonnegative verification candidate
-- statement:
--   A nonnegative smooth-enough candidate can be cut off smoothly outside a compact region while retaining its jets on a prescribed positive reserve band.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.compactVerificationCutoff (v : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (n : ℕ∞) (hv : ContDiffOn ℝ n v (Ioi 0)) (hnonneg : ∀ t : ℝ, 0 ≤ v t) :
    ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧
      (∀ t, 0 ≤ f t ∧ f t ≤ v t) ∧
      (∀ t ≤ a/4, f t = 0) ∧ (∀ t ≥ b+2, f t = 0) ∧
      (∀ t ∈ Icc a b, f =ᶠ[𝓝 t] v) := by sorry
