-- Prove2me | Theorems.hex_37.hex_9d.Thm_ProperEqExtensive_Sec4_ustar_parent_eq_max
-- name    : ProperEqExtensive.Sec4.ustar_parent_eq_max
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:23:27.307305+00:00
-- url     : https://prove2.me/theorems/379d6aa0-1d79-58b9-8477-5f761a2c3a2f
-- title:
--   $u^\ast(p_j)=\max_{a\in A_j}u^\ast(ja)$
-- statement:
--   Let $X\subset\mathbb R^{\Sigma}$ be the sequence-form polytope of a tree-form decision problem and $u\in\mathbb R^\Sigma$ a utility vector. For a sequence $\sigma$ let
--   $$u^\ast(\sigma)=\max\{\langle x,u\rangle : x\in X,\ x[\sigma]=1\}$$
--   be the value of LP (3), the best value attainable by a strategy that plays to $\sigma$. Then for every decision point $j$ with parent sequence $p_j$ and actions $A_j$,
--
--   $$u^\ast(p_j)=\max_{a\in A_j}u^\ast(ja).$$
--
--   That is, every action's value is at most the parent's, and some action attains it. This is the recursion behind step 2 of the circuit construction in Lemma 5.4 ("$u^\ast(\sigma_i)$ … can be done using an iterative bottom-up pass through the sequence-form tree of player $i$, using max and sum gates"), and the max gates in the LCP of Lemma 5.5.
--
--   **Formalization Note** $u^\ast$ is `TFDP.ustar` (a supremum over the face $\{x\in X: x[\sigma]=1\}$), and $A_j$ is `TFDP.acts j`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), LP (3), p. 9 (PDF p. 11), and the proof of Lemma 5.4, step 2, p. 14 (PDF p. 16): 'For each sequence σ_i ∈ Σ_i, compute u*(σ_i) … using an iterative bottom-up pass … using max and sum gates'; also the max constraints in the LCP after Lemma 5.5 (p. 15).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ustar_parent_eq_max (T : TFDP) (u : Fin T.m → ℝ) (j : Fin T.k) :
    (∀ a ∈ T.acts j, T.ustar u a ≤ T.ustar u (T.parent j)) ∧
      ∃ a ∈ T.acts j, T.ustar u a = T.ustar u (T.parent j) := by sorry

end ProperEqExtensive.Sec4
