-- Prove2me | Theorems.hex_3a.hex_5d.Thm_Chemotaxis_Paper1_capWeight_segmentAverage_sq_integrable_and_integral_le
-- name    : Chemotaxis.Paper1.capWeight_segmentAverage_sq_integrable_and_integral_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:50:48.61395+00:00
-- url     : https://prove2.me/theorems/3a5d5e6e-a0dc-563a-91f8-bd767e713008
-- title:
--   Conditional weighted square estimate for spatial segment averages
-- statement:
--   Let $\eta,R,h\in\mathbb R$ with $\eta\ge0$. The displacement $h$ may have either sign or be zero. For the spatial coordinate $x\in\mathbb R$, let $w(x)=e^{2\eta x}/(1+e^{2\eta(x-R)})$, where $\eta$ is the exponential rate and $R$ is the cap location. For a continuous real function $f$ on $\mathbb R$, write $A_h f(x)=\int_0^1 f(x+rh)\,dr$, where $r$ parametrizes the segment from $x$ to $x+h$. The result is conditional on Lebesgue integrability of $w|f|^2$ on the line.
--
--   1. The weighted square $w|A_h f|^2$ is integrable on $\mathbb R$.
--   2. Its integral satisfies
--   $$
--   \int_{\mathbb R}w(x)|A_h f(x)|^2\,dx
--   \le e^{2\eta|h|}\int_{\mathbb R}w(x)|f(x)|^2\,dx.
--   $$
--
--   The result controls the weighted square integral of a segment average by the original weighted square integral with an explicit factor depending on the displacement.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityHomogeneousDQ.lean, lines 39-180, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_77.hex_dc.Def_Chemotaxis_Paper1_Theorem12TentWeightFiniteness
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem Chemotaxis.Paper1.capWeight_segmentAverage_sq_integrable_and_integral_le
    {eta R h : ℝ} (heta : 0 ≤ eta) {f : ℝ → ℝ}
    (hf : Continuous f)
    (hint : Integrable (fun x : ℝ =>
      capWeight eta R x * |f x| ^ 2)) :
    Integrable (fun x : ℝ => capWeight eta R x *
        |∫ r in (0 : ℝ)..1, f (x + r * h)| ^ 2) ∧
      (∫ x : ℝ, capWeight eta R x *
          |∫ r in (0 : ℝ)..1, f (x + r * h)| ^ 2) ≤
        Real.exp (2 * eta * |h|) *
          ∫ x : ℝ, capWeight eta R x * |f x| ^ 2 := by sorry
