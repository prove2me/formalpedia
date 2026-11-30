-- Prove2me | Theorems.hex_41.hex_cb.Thm_PLCMarkets_Rationality_PLConcave_eventually_right_gain
-- name    : PLCMarkets.Rationality.PLConcave.eventually_right_gain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:07:29.791511+00:00
-- url     : https://prove2.me/theorems/41cb2e6d-692f-513b-8fe8-8dba4a8eccd1
-- title:
--   Right marginal gain of a piecewise-linear concave function
-- statement:
--   **Right-hand marginal gain of a piecewise-linear concave function.**
--
--   Let $f$ be piecewise linear and concave on $\mathbb R_{\ge0}$, with breakpoints $B_k=a_1+\dots+a_k$, slopes $c_1\ge\dots\ge c_m$ on the bounded segments and $c_\infty$ on the unbounded one. Let $x\ge0$ and let $\sigma$ be a piece that is not full at $x$ (a bounded segment $[B_{k-1},B_k]$ with $x<B_k$, or the unbounded segment), with slope $c_\sigma$. Then for all sufficiently small $\varepsilon>0$,
--   $$f(x+\varepsilon)-f(x)\;\ge\;c_\sigma\,\varepsilon .$$
--
--   The right derivative of $f$ at $x$ is the slope of the first non-full segment, which by concavity is at least the slope of any non-full piece. The statement is used to show that a buyer at an optimal bundle cannot have a non-full piece of positive bang per buck that she could still afford.
-- source:
--   Vazirani–Yannakakis, Market Equilibrium under Separable, Piecewise-Linear, Concave Utilities, J. ACM 58(3) Article 10 (2011), https://doi.org/10.1145/1970392.1970394, §3.1 (p. 10:7): forced / flexible / undesirable segments and bang per buck; used in the proof of Theorem 4.1 (p. 10:9)

import Mathlib
import Definitions.hex_a0.hex_43.Def_PLCMarkets_Rationality_PLPieces

open Filter Topology in
theorem PLCMarkets.Rationality.PLConcave.eventually_right_gain
    (f : PLCMarkets.Rationality.PLConcave) (x : ℝ) (hx : 0 ≤ x)
    (σ : Option (Fin f.segs.length)) (hσ : f.IsUp x σ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (f.pslope σ : ℝ) * ε ≤ f.eval (x + ε) - f.eval x := by sorry
