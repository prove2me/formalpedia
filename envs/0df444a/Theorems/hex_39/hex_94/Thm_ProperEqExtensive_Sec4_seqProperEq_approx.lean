-- Prove2me | Theorems.hex_39.hex_94.Thm_ProperEqExtensive_Sec4_seqProperEq_approx
-- name    : ProperEqExtensive.Sec4.seqProperEq_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:54:47.544849+00:00
-- url     : https://prove2.me/theorems/39945e76-673f-577b-af00-85851b76f99f
-- title:
--   Sequentially proper equilibria are $\delta$-approximated by $\varepsilon$-sequentially proper equilibria with arbitrarily small $\varepsilon$
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form and let $x^\ast$ be a sequentially proper equilibrium (Section 4): the limit of $\varepsilon^{(t)}$-sequentially proper equilibria $x^{(t)}$, where $\varepsilon^{(t)}>0$ and $\varepsilon^{(t)}\to0$. Then for every $\delta>0$ and $\varepsilon_0>0$ there are $\varepsilon\in(0,\varepsilon_0)$ and an $\varepsilon$-sequentially proper equilibrium $y$ with
--
--   $$\|y-x^\ast\|_2<\delta,$$
--
--   where $\|\cdot\|_2$ is the Euclidean distance over all coordinates of all players.
--
--   This is the quantitative form of the limit definition. It connects exact sequentially proper equilibria to the approximation problem of Section 2.2.2, where solutions are measured in Euclidean distance $\delta$ from an exact equilibrium. In the reductions, a small enough $\varepsilon$ yields an $\varepsilon$-sequentially proper equilibrium that is $\delta$-close to an exact one.
--
--   **Formalization Note** The distance is `EFG.profDist`, the square root of the sum of squared coordinate differences.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, p. 10 (PDF p. 12): sequentially proper equilibria as limits; Section 2.2.2: delta-near (Euclidean distance) approximation notion.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem seqProperEq_approx (Γ : EFG) (x : Γ.Profile) (hx : Γ.IsSeqProperEq x) (δ ε₀ : ℝ)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) :
    ∃ ε y, 0 < ε ∧ ε < ε₀ ∧ Γ.IsEpsSeqProperEq ε y ∧ Γ.profDist y x < δ := by sorry

end ProperEqExtensive.Sec4
