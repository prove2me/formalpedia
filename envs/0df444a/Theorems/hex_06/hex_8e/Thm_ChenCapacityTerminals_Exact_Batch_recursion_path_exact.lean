-- Prove2me | Theorems.hex_06.hex_8e.Thm_ChenCapacityTerminals_Exact_Batch_recursion_path_exact
-- name    : ChenCapacityTerminals.Exact.Batch.recursion_path_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:11:43.66764+00:00
-- url     : https://prove2.me/theorems/068e65bc-b894-5114-bdc3-f8af11972ac3
-- title:
--   Theorem 3.2 induction: along any recursion path, leaf minimum cuts have the original pair value
-- statement:
--   This is the induction in the proof of Theorem 3.2 of the source (Conditioned terminal batching [Qua26]): "By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in $D$. Thus a cut reported at a leaf has the original pair value, including when it is strictly below $U$." Every flow call along the path is made by a lawful exact oracle.
--
--   Let $O$ be a lawful exact oracle, and let $G$ be a valid directed network on $V$ with root $r\in V$. A root-to-leaf path of the recursion is a list of levels $(J_1,U_1),\dots,(J_k,U_k)$ with all $U_i>0$. Starting from $H_0=G$, level $i$ does the following:
--   1. take the active group $J_i\cap(V(H_{i-1})\setminus\{r\})$;
--   2. find its Lemma 3.1 region $B_i$ with one oracle call on the supersink network of $H_{i-1}$, using a fresh supersink;
--   3. let $H_i$ be the restriction of $H_{i-1}$ to $B_i$: keep the arcs with head in $B_i$ and redirect their other tails to $r$.
--
--   Let $H_k$ be the final region. Then:
--   1. $H_k$ is a valid network containing $r$, and $V(H_k)\setminus\{r\}\subseteq V\setminus\{r\}$;
--   2. for every terminal $t$ that belongs to every $J_i$, every minimum $r$-$t$ sink side of $H_k$ is a minimum $r$-$t$ sink side of $G$.
--
--   So a cut reported at a leaf has the original pair value.
--
--   **Formalization Note.** The supersink is `dummy H`, the supersink network is `enclosureNetwork`, the path is a `List (Finset ℕ × ℝ)` folded from the left, and optimality is `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), proof of Theorem 3.2: 'By induction down the tree, each remaining terminal has a minimum side of the same value in its current region as in D. Thus a cut reported at a leaf has the original pair value, including when it is strictly below U.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem recursion_path_exact (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    -- a root-to-leaf path of the recursion: at each level a group J and a threshold U > 0
    (steps : List (Finset ℕ × ℝ)) (hU : ∀ p ∈ steps, 0 < p.2) :
    -- one level: find the Lemma 3.1 region B of the active group with one oracle call
    -- (supersink dummy H), then restrict to B, redirecting external tails to the root
    let step : Network → Finset ℕ × ℝ → Network := fun H p =>
      let J := p.1 ∩ (H.vertices \ {r})
      let B := (O ⟨enclosureNetwork H J p.2 (dummy H), r, dummy H⟩).shore.erase (dummy H)
      ⟨insert r B, (H.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else r, e.head, e.capacity⟩)⟩
    let Hf : Network := steps.foldl step G
    -- the final region is a valid rooted network inside G ...
    Hf.Valid ∧ r ∈ Hf.vertices ∧ Hf.vertices \ {r} ⊆ G.vertices \ {r} ∧
    -- ... and for a terminal active at every level, a minimum r-t side of the final region
    -- is a minimum r-t side of G: the leaf reports the original pair value
    ∀ t, (∀ p ∈ steps, t ∈ p.1) → ∀ Y, OptimalPair Hf r t Y → OptimalPair G r t Y := by sorry

end ChenCapacityTerminals.Exact.Batch
