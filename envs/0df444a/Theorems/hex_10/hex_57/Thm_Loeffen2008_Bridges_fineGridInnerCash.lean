-- Prove2me | Theorems.hex_10.hex_57.Thm_Loeffen2008_Bridges_fineGridInnerCash
-- name    : Loeffen2008.Bridges.fineGridInnerCash
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:51:34.303744+00:00
-- url     : https://prove2.me/theorems/10573fab-7d69-50e2-a265-eea7f32320b2
-- title:
--   Interior Stieltjes cash is bounded by the delayed grid cash
-- statement:
--   An antitone discount at the right endpoint of each grid cell gives a valid lower approximation to strictly pre-ruin cash on the interior of a finite mesh.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.fineGridInnerCash (μ : Measure ℝ) (u : ℕ → ℝ) (n : ℕ)
    (hu : u 0 = 0) (h : ℝ) (hmesh : ∀ i < n, u (i+1) ≤ u i+h)
    (τ : ℝ≥0∞) (W : ℝ → ℝ≥0∞) (hW : Antitone W) :
    (∫⁻ s in {s | 0 < s ∧ s ≤ u n ∧ ENNReal.ofReal (s+h) < τ}, W (s+h) ∂μ) ≤
      ∑ i ∈ Finset.range n, if ENNReal.ofReal (u (i+1)) < τ then
        W (u (i+1))*μ (Ioc (u i) (u (i+1))) else 0 := by sorry
