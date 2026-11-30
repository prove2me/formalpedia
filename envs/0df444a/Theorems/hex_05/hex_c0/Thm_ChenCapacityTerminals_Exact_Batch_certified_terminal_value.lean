-- Prove2me | Theorems.hex_05.hex_c0.Thm_ChenCapacityTerminals_Exact_Batch_certified_terminal_value
-- name    : ChenCapacityTerminals.Exact.Batch.certified_terminal_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:32:56.004148+00:00
-- url     : https://prove2.me/theorems/05c06b35-9a49-5ae5-8555-d01698372e53
-- title:
--   Theorem 3.2: a terminal certified at any recursion level has original pair value $\ge U$
-- statement:
--   This is the certification guarantee of Theorem 3.2: "a deterministic algorithm … certifies that all others have value at least $U$." Its proof says: "For each half $J_i$, compute its minimizing region $B_i$ in the current graph by Lemma 3.1. Mark $J_i\setminus B_i$ as certified."
--
--   Let the capacities be nonnegative and $U>0$. A recursion path is a chain of regions $R_0\supseteq R_1\supseteq\dots\supseteq R_{l+1}$, where $R_0$ is the nonroot set and each $R_{j+1}$ minimizes $f(X)-U|J_j\cap X|$ over $X\subseteq R_j$. Let $t$ be a terminal that survives the levels before $l$ ($t\in J_j\cap R_{j+1}$ for $j<l$) and is marked as certified at level $l$ ($t\in J_l$, $t\notin R_{l+1}$). Then every side $S\subseteq R_0$ containing $t$ satisfies
--   $$f(S)\ge U .$$
--   That is, $t$'s pair value in the original graph is at least $U$, so the certificate is correct.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Theorem 3.2 ('certifies that all others have value at least U') and its proof ('Mark Ji \ Bi as certified ... By induction down the tree').

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

open Finset in
theorem certified_terminal_value {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (U : ℝ) (hU : 0 < U)
    -- regions of the recursion: R 0 is the nonroot set, R (j+1) the minimizing region in R j
    (R : ℕ → Finset V) (J : ℕ → Finset V) (l : ℕ)
    (hsub : ∀ j ≤ l, R (j + 1) ⊆ R j)
    (hmin : ∀ j ≤ l, ∀ X : Finset V, X ⊆ R j →
      (arcs.sum fun e => if tl e ∉ R (j + 1) ∧ hd e ∈ R (j + 1) then c e else 0) -
          U * (J j ∩ R (j + 1)).card ≤
        (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J j ∩ X).card)
    -- the terminal t survives the levels before l and is certified (marked) at level l
    (t : V) (hsurv : ∀ j < l, t ∈ J j ∧ t ∈ R (j + 1)) (htJ : t ∈ J l) (htB : t ∉ R (l + 1)) :
    -- then t has pair value at least U in the original graph
    ∀ S : Finset V, S ⊆ R 0 → t ∈ S →
      U ≤ arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0 := by sorry

end ChenCapacityTerminals.Exact.Batch
