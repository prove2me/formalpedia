-- Prove2me | Theorems.hex_02.hex_f3.Thm_ProperEqExtensive_Sec21_pure_one_action
-- name    : ProperEqExtensive.Sec21.pure_one_action
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:45:52.491482+00:00
-- url     : https://prove2.me/theorems/02f3c090-6bbe-5b17-b140-325651e1a711
-- title:
--   A pure sequence-form strategy picks exactly one action at each reached decision point
-- statement:
--   Let $X$ be the sequence-form polytope of a tree-form decision problem and $S$ its pure strategies, the $0/1$ points of $X$. Let $s\in S$ and let $j$ be a decision point with parent sequence $p_j$ and actions $A_j$. Then:
--
--   1. if $s[p_j]=1$, meaning $s$ reaches $j$, then $s$ plays exactly one action at $j$: there is a unique $a\in A_j$ with $s[ja]=1$;
--   2. if $s[p_j]=0$, meaning $s$ does not reach $j$, then $s[ja]=0$ for every $a\in A_j$.
--
--   This identifies the $0/1$ points of $X$ with the classical notion of a pure strategy, which picks one action at every reached decision point (Section 2.1). It follows from the flow constraint
--
--   $$s[p_j]=\sum_{a\in A_j}s[ja]$$
--
--   with $0/1$ values.
--
--   **Formalization Note** The pure strategies are `TFDP.pure` and the actions at $j$ are `TFDP.acts j`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, pp. 4-5 (PDF pp. 6-7): sequence-form constraints and pure strategies.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem pure_one_action (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) (j : Fin T.k) :
    (s (T.parent j) = 1 → ∃! a, a ∈ T.acts j ∧ s a = 1) ∧
      (s (T.parent j) = 0 → ∀ a ∈ T.acts j, s a = 0) := by sorry

end ProperEqExtensive.Sec21
