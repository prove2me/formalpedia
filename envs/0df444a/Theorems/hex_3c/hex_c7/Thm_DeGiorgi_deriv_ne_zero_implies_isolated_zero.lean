-- Prove2me | Theorems.hex_3c.hex_c7.Thm_DeGiorgi_deriv_ne_zero_implies_isolated_zero
-- name    : DeGiorgi.deriv_ne_zero_implies_isolated_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:56:23.012704+00:00
-- url     : https://prove2.me/theorems/3cc7d3ee-930a-5403-940a-057a1aaaff9d
-- title:
--   De Giorgi: deriv ne zero implies isolated zero
-- statement:
--   **Core lemma**: if `f` is differentiable at `x` with `f(x) = 0` and
--   `f'(x) ≠ 0`, then `f(x+h) ≠ 0` for all sufficiently small `h ≠ 0`.
--
--   Proof: the little-o condition gives `|f(x+h) - c·h| ≤ (|c|/2)·|h|` for small `h`.
--   Since `f(x) = 0`, triangle inequality gives `|f(x+h)| ≥ |c|·|h|/2 > 0`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L39-L54
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean#L39-L54

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.deriv_ne_zero_implies_isolated_zero {f : ℝ → ℝ} {x : ℝ} {c : ℝ}
    (hf : HasDerivAt f c x) (hfx : f x = 0) (hc : c ≠ 0) :
    ∃ δ > 0, ∀ h, 0 < |h| → |h| < δ → f (x + h) ≠ 0 := by sorry
