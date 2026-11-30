-- Prove2me | Theorems.hex_1c.hex_ff.Thm_ChenCapacityTerminals_Exact_Batch_surviving_terminal_value
-- name    : ChenCapacityTerminals.Exact.Batch.surviving_terminal_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:16:29.761225+00:00
-- url     : https://prove2.me/theorems/1cffb7cb-1823-4299-8547-82bde2138e16
-- title:
--   Theorem 3.2 induction: a surviving terminal keeps its pair value in every nested region
-- statement:
--   This is the induction in the proof of Theorem 3.2 (conditioned terminal batching): "By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in $D$."
--
--   Let $f$ be the entering-capacity function of $D$, with nonnegative capacities, and let $U>0$. A recursion path is a chain of regions
--   $$R_0\supseteq R_1\supseteq\dots\supseteq R_L ,$$
--   where $R_0$ is the set of nonroots and $R_{l+1}$ minimizes $f(X)-U|J_l\cap X|$ over $X\subseteq R_l$ for the active group $J_l$. This is Lemma 3.1 applied in the restriction to $R_l$; a restriction keeps the entering capacity of each of its subsets. Let $t$ be a terminal that survives every level: $t\in J_l\cap R_{l+1}$ for all $l<L$. Then for every side $S\subseteq R_0$ with $t\in S$ there is a side $S'\subseteq R_L$ with $t\in S'$ and
--   $$f(S')\le f(S).$$
--
--   So the minimum $t$-side value inside the final region equals its value in $D$, and a cut reported at a leaf has the original pair value.
--
--   **Formalization Note.** The regions and groups are sequences `R`, `J`. The minimizer property at each level is a hypothesis quantified over subsets of the previous region.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Theorem 3.2: 'If Ji ∩ Bi is nonempty, recurse with that list on the restriction to Bi. By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in D.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

open Finset in
theorem surviving_terminal_value {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (U : ℝ) (hU : 0 < U)
    -- regions of the recursion: R 0 is the nonroot set, R (l+1) the minimizing region in R l
    (R : ℕ → Finset V) (J : ℕ → Finset V) (L : ℕ)
    (hsub : ∀ l < L, R (l + 1) ⊆ R l)
    (hmin : ∀ l < L, ∀ X : Finset V, X ⊆ R l →
      (arcs.sum fun e => if tl e ∉ R (l + 1) ∧ hd e ∈ R (l + 1) then c e else 0) -
          U * (J l ∩ R (l + 1)).card ≤
        (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J l ∩ X).card)
    -- a terminal that survives every level
    (t : V) (ht : ∀ l < L, t ∈ J l ∧ t ∈ R (l + 1)) :
    -- every side of t in D can be replaced by a no more expensive side inside the final region
    ∀ S : Finset V, S ⊆ R 0 → t ∈ S →
      ∃ S' : Finset V, S' ⊆ R L ∧ t ∈ S' ∧
        (arcs.sum fun e => if tl e ∉ S' ∧ hd e ∈ S' then c e else 0) ≤
          arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0 := by sorry

end ChenCapacityTerminals.Exact.Batch
