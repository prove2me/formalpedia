-- Prove2me | Theorems.hex_0d.hex_c7.Thm_ProperEqExtensive_Sec4_ustar_attained
-- name    : ProperEqExtensive.Sec4.ustar_attained
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:45:54.480091+00:00
-- url     : https://prove2.me/theorems/0dc7f583-e2a6-5a0a-baf1-1dee623ff5fd
-- title:
--   LP (3) attains its maximum $u^\ast(\sigma)$
-- statement:
--   Let $X\subset\mathbb R^\Sigma$ be the sequence-form polytope of a tree-form decision problem, $u\in\mathbb R^\Sigma$ a utility vector and $\sigma\in\Sigma$ a sequence. The linear program (3) of the paper,
--
--   $$u^\ast(\sigma)=\max\ \langle x,u\rangle\quad\text{s.t.}\quad x\in X,\ x[\sigma]=1,$$
--
--   has an optimal solution: there is $x^\ast\in X$ with $x^\ast[\sigma]=1$ and $\langle u,x^\ast\rangle=u^\ast(\sigma)$, and $\langle u,y\rangle\le\langle u,x^\ast\rangle$ for every $y\in X$ with $y[\sigma]=1$.
--
--   The paper writes LP (3) with "max". This lemma justifies that: the supremum defining $u^\ast(\sigma)$ is attained, so $u^\ast(\sigma)$ is the value achieved by some best strategy that plays to $\sigma$ with probability one. This is the quantity that drives the $\varepsilon$-sequentially proper best-response condition of Section 4.
--
--   **Formalization Note** $u^\ast$ is `TFDP.ustar`, defined as the supremum of $\langle u,\cdot\rangle$ over the face $\{x\in X: x[\sigma]=1\}$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 4, LP (3), p. 9 (PDF p. 11): 'u*(σ) is the optimal value of the linear program max⟨x,u⟩ s.t. x∈X, x[σ]=1'.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ustar_attained (T : TFDP) (u : Fin T.m → ℝ) (σ : Fin T.m) :
    ∃ x ∈ T.seqPoly, x σ = 1 ∧ ip u x = T.ustar u σ ∧
      ∀ y ∈ T.seqPoly, y σ = 1 → ip u y ≤ ip u x := by sorry

end ProperEqExtensive.Sec4
