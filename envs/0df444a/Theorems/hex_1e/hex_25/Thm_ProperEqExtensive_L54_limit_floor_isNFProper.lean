-- Prove2me | Theorems.hex_1e.hex_25.Thm_ProperEqExtensive_L54_limit_floor_isNFProper
-- name    : ProperEqExtensive.L54.limit_floor_isNFProper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:34:51.90075+00:00
-- url     : https://prove2.me/theorems/1e250d7d-7801-556f-8a8b-140413ff3f67
-- title:
--   Lemma 5.4 (limit step): limits of ε-sequentially proper equilibria are normal-form proper
-- statement:
--   Let $\Gamma$ be an extensive-form game and let $\varepsilon \mapsto x^{(\varepsilon)}$ be any family of profiles such that, for every $\varepsilon \in (0,1]$, $x^{(\varepsilon)}$ is an $\varepsilon$-sequentially proper equilibrium in the LP (4) convention: every player $i$ plays $x_i^{(\varepsilon)} \in X_i$ with $x_i^{(\varepsilon)}[\sigma] \ge (\varepsilon/2)^{d_i}$ for every sequence $\sigma$, and
--
--   $$
--   u_i^*(\sigma) < u_i^*(\sigma') \implies x_i^{(\varepsilon)}[\sigma] \le \varepsilon\, x_i^{(\varepsilon)}[\sigma'],
--   $$
--
--   where $u_i^*$ is computed from player $i$'s utility vector against $x_{-i}^{(\varepsilon)}$. Then every cluster point $x^*$ of $x^{(\varepsilon)}$ as $\varepsilon \to 0^+$ is a normal-form proper equilibrium of $\Gamma$.
--
--   This is the step of Lemma 5.4 that turns the fixed points of the circuit into normal-form proper equilibria; it combines the definition of sequentially proper equilibria with Theorem 4.2.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Lemma 5.4, p. 14 (PDF p. 16), last sentence of the statement ("and therefore every limit point of $\{x^{(\epsilon)}\}_{\epsilon\to0^+}$ is a normal-form proper equilibrium"), using Theorem 4.2

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

namespace ProperEqExtensive.L54

open ProperEqExtensive

theorem limit_floor_isNFProper (Γ : EFG) (f : ℝ → Γ.Profile)
    (hf : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Γ.IsEpsSeqProperEqFloor ε (f ε)) (xs : Γ.Profile)
    (hxs : MapClusterPt xs (𝓝[>] (0 : ℝ)) f) : Γ.IsNFProperEqPoint xs := by sorry

end ProperEqExtensive.L54
