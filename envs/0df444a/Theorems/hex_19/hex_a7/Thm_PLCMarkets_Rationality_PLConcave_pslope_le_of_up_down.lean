-- Prove2me | Theorems.hex_19.hex_a7.Thm_PLCMarkets_Rationality_PLConcave_pslope_le_of_up_down
-- name    : PLCMarkets.Rationality.PLConcave.pslope_le_of_up_down
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:07:23.932834+00:00
-- url     : https://prove2.me/theorems/19a7d36d-0357-5259-98b3-021ed2af047f
-- title:
--   Non-full pieces have slope at most that of bought pieces
-- statement:
--   **Non-full pieces have smaller slopes than bought pieces.**
--
--   Let $f$ be piecewise linear and concave on $\mathbb R_{\ge0}$, with breakpoints $B_k=a_1+\dots+a_k$, slopes $c_1\ge\dots\ge c_m$ on the bounded segments and $c_\infty\le c_m$ on the unbounded one, and let $x\in\mathbb R$. If the piece $\sigma$ is not full at $x$ (a bounded segment with $x<B_k$, or the unbounded segment) and the piece $\tau$ is partly bought at $x$ (a bounded segment with $B_{k-1}<x$, or the unbounded segment when $B_m<x$), then
--   $$c_\sigma\;\le\;c_\tau .$$
--
--   Equivalently, the set of supergradients of $f$ at $x$ described by these two families of pieces is a nonempty interval. In the market setting this is the case of a single good in the pairwise bang-per-buck conditions.
-- source:
--   Vazirani–Yannakakis, Market Equilibrium under Separable, Piecewise-Linear, Concave Utilities, J. ACM 58(3) Article 10 (2011), https://doi.org/10.1145/1970392.1970394, §3.1 (p. 10:7): forced / flexible / undesirable segments and bang per buck; used in the proof of Theorem 4.1 (p. 10:9)

import Mathlib
import Definitions.hex_a0.hex_43.Def_PLCMarkets_Rationality_PLPieces

theorem PLCMarkets.Rationality.PLConcave.pslope_le_of_up_down
    (f : PLCMarkets.Rationality.PLConcave) (x : ℝ)
    (σ τ : Option (Fin f.segs.length)) (hσ : f.IsUp x σ) (hτ : f.IsDown x τ) :
    f.pslope σ ≤ f.pslope τ := by sorry
