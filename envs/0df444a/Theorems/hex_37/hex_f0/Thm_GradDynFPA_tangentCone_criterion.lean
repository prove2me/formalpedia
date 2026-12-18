-- Prove2me | Theorems.hex_37.hex_f0.Thm_GradDynFPA_tangentCone_criterion
-- name    : GradDynFPA.tangentCone_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:37:45.443778+00:00
-- url     : https://prove2.me/theorems/37f0e674-af85-5b5c-b53f-4ed51c26800f
-- title:
--   Tangent vectors to a simplex and to a product of simplices
-- statement:
--   These are the sufficient conditions (1)-(2) for a vector to be tangent to the probability simplex.
--
--   1. Let $y\in\Delta(\alpha)$ and $v\in\mathbb R^\alpha$. Suppose $\mathbf 1^\top v=0$ and $v(a)\ge0$ for every $a$ with $y(a)=0$. Then
--   $$v\in TC_{\Delta(\alpha)}[y].$$
--   2. The same holds for a product of simplices $X=\times_i\Delta(A_i)$. If $x\in X$, $\mathbf 1^\top v_i=0$ for every $i$, and $v_i(a)\ge0$ whenever $x_i(a)=0$, then
--   $$v\in TC_X[x].$$
--
--   In fact $x+\delta v\in X$ for some $\delta>0$, so $v=\delta^{-1}\big((x+\delta v)-x\big)$ already lies in the pointed cone $\{\gamma(y-x)\}$. This criterion is how tangentiality of the quadratic and cubic potentials is checked from their explicit gradients.
-- source:
--   Ahunbay, Zheng and Lin, arXiv:2606.05108v1, Section 2.2, conditions (1)-(2) after Definition 6 (p. 8).

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_13.hex_f2.Def_GradDynFPA_IsOGARun
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS

namespace GradDynFPA

open Finset

theorem tangentCone_criterion :
    (∀ {α : Type*} [Fintype α] [DecidableEq α] (y v : α → ℝ), y ∈ stdSimplex ℝ α →
      ∑ a, v a = 0 → (∀ a, y a = 0 → 0 ≤ v a) →
      v ∈ tangentCone (stdSimplex ℝ α) y) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
      [∀ i, DecidableEq (A i)] (x v : Profile A), x ∈ mixedProfiles A →
      (∀ i, ∑ a, v i a = 0) → (∀ i a, x i a = 0 → 0 ≤ v i a) →
      v ∈ tangentCone (mixedProfiles A) x) := by sorry
end GradDynFPA
