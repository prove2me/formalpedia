-- Prove2me | Theorems.hex_0d.hex_c2.Thm_ProperEqExtensive_Sec4_seqProper_limit_support
-- name    : ProperEqExtensive.Sec4.seqProper_limit_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:59:47.554503+00:00
-- url     : https://prove2.me/theorems/0dc2abc0-5e85-5c09-8a25-62b4a7b2832b
-- title:
--   Limits of $\varepsilon$-sequentially proper best responses vanish on suboptimal sequences
-- statement:
--   Let $X$ be the sequence-form polytope of a tree-form decision problem, $u$ a utility vector, and $u^\ast(\sigma)$ the value of LP (3). Let $x^{(t)}$ be $\varepsilon^{(t)}$-sequentially proper best responses to $u$ (Section 4: $x^{(t)}\in X$ is fully mixed and $x^{(t)}[\sigma]\le\varepsilon^{(t)}x^{(t)}[\sigma']$ whenever $u^\ast(\sigma)<u^\ast(\sigma')$). Suppose $\varepsilon^{(t)}\to0$ and $x^{(t)}\to x^\ast$. Then $x^\ast$ puts no mass on sequences that are suboptimal to commit to:
--
--   $$u^\ast(\sigma)<u^\ast(\varnothing)\ \Longrightarrow\ x^\ast[\sigma]=0 .$$
--
--   Taking $\sigma'=\varnothing$ in the sequential-properness condition gives $x^{(t)}[\sigma]\le\varepsilon^{(t)}$. This shows that limits of $\varepsilon$-sequentially proper best responses are supported on sequences that can be reached by an optimal strategy, which is the first step in recognising such limits as best responses (sequentially proper equilibria, Section 4).
--
--   **Formalization Note** The best-response notion is `TFDP.IsSeqProperBR`. Convergence is coordinatewise, in the product topology.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 10 (PDF p. 12): definition of ε-sequentially proper best responses (condition x[σ] ≤ ε·x[σ'] whenever u*(σ) < u*(σ'), for all pairs) and of sequentially proper equilibria as limit points.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProper_limit_support (T : TFDP) (u : Fin T.m → ℝ) (x : ℕ → Fin T.m → ℝ) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hx : ∀ t, T.IsSeqProperBR u (ε t) (x t))
    (xs : Fin T.m → ℝ) (hlim : Tendsto x atTop (𝓝 xs)) :
    ∀ σ, T.ustar u σ < T.ustar u T.root → xs σ = 0 := by sorry

end ProperEqExtensive.Sec4
