-- Prove2me | Theorems.hex_23.hex_02.Thm_collatz_inverse_run_chain_reach_and_height
-- name    : collatz_inverse_run_chain_reach_and_height
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-11-30T21:31:30.042501+00:00
-- url     : https://prove2.me/theorems/230212cd-698c-5e5f-b3af-0f564613dd4f
-- title:
--   Exact Collatz return times and height bounds for finite chains of inverse runs
-- statement:
--   An inverse run from $x_i$ to $x_{i+1}$ is specified by nonnegative $e_i,h_i$ and a positive integer $q_i$ satisfying
--   $$2^{e_i}x_i+1=3^{h_i}q_i,\qquad x_{i+1}+1=2^{h_i}q_i.$$
--   For a chain of $s$ such runs, the ordinary Collatz orbit of $x_s$ reaches $x_0$ in exactly $\sum_{i<s}(2h_i+e_i)$ steps (the asserted time need not be the first visit). For any nonnegative integers $A\le B$ with $3^A\le2^B$, every intermediate value satisfies
--   $$(2^{e_i}x_i+1)^{A^{s-i}}\le(x_s+1)^{B^{s-i}}\qquad(0\le i<s).$$
--   For example, take $A=29,B=46$. For three runs ending at $x_3<n$, $n>1$, the successive quantities $2^{e_i}x_i+1$ are strictly below $n^4,n^3,n^2$. These bounds make the arithmetic search finite at each positive starting endpoint.
-- source:
--   Derived here from the identities defining inverse odd runs, extending the two-run criterion on Prove2Me (https://prove2.me/theorems/23861851-bf9c-46bb-b5ca-3a429c228915) used in the 27 modulo 32 branch (https://prove2.me/theorems/20acab9f-1642-5317-8d00-78b3b68e3049).

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem collatz_inverse_run_chain_reach_and_height (s A B : ℕ) (x e h q : ℕ → ℕ)
    (hAB : A ≤ B) (hcost : (3:ℕ)^A ≤ 2^B)
    (hchain : ∀ i < s, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
      x (i+1)+1 = 2^(h i)*q i) :
    collatzStep^[∑ i ∈ Finset.range s, (2*h i+e i)] (x s) = x 0 ∧
      ∀ i < s, (2^(e i)*x i+1)^(A^(s-i)) ≤ (x s+1)^(B^(s-i)) := by sorry
