-- Prove2me | Theorems.hex_31.hex_19.Thm_FoundationsML_MultiClass_ddag_list_evaluation_path
-- name    : FoundationsML.MultiClass.ddag_list_evaluation_path
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:08:55.164772+00:00
-- url     : https://prove2.me/theorems/31196965-71bf-5405-9fb0-85db6624aaae
-- title:
--   Decision DAG evaluation as list elimination: $N-1$ node evaluations, and output $y$ iff every $y$-node on the path prefers $y$ (Platt–Cristianini–Shawe-Taylor, Section 2)
-- statement:
--   This formalizes the list-elimination description of Decision DAGs (DDAGs) in Section 2 of Platt, Cristianini and Shawe-Taylor, *Large Margin DAGs for Multiclass Classification* (NIPS 1999).
--
--   A DDAG on $N\ge1$ classes, labelled $0,\dots,N-1$, has one decision node for each pair $i<k$, the **$ik$-node**. Fix an input $x$ and let $g(i,k)\in\{0,1\}$ be the output of the binary function at the $ik$-node:
--
--   - if $g(i,k)=1$, the node is exited via the right edge and class $i$ is eliminated;
--   - if $g(i,k)=0$, it is exited via the left edge and class $k$ is eliminated.
--
--   Evaluation starts from the list $[0,N-1]$ of all classes. A list $[i,k]$ with $i<k$ is tested at the $ik$-node, which removes one of its two end classes:
--   $$
--   [i,k]\ \longmapsto\ \begin{cases}[i+1,k]&\text{if }g(i,k)=1,\\ [i,k-1]&\text{if }g(i,k)=0.\end{cases}
--   $$
--   Let $[i_t,k_t]$ be the list after $t$ evaluations. The decision $D(x)$ is the class that remains. The **$y$-nodes** are the decision nodes involving class $y$; the $y$-node $ik$ **prefers $y$** if it eliminates the other class.
--
--   **Theorem.**
--
--   1. For $t\le N-1$, the list after $t$ evaluations is a contiguous block of classes $i_t\le k_t<N$ containing exactly $N-t$ classes, that is, $k_t-i_t=N-1-t$. Equivalently, the $t$-th evaluated node lies in layer $t+1$ of the triangle.
--   2. After $N-1$ evaluations exactly one class remains: $i_{N-1}=k_{N-1}$. This class is $D(x)$.
--   3. For every class $y<N$,
--   $$
--   D(x)=y\iff\text{every }y\text{-node on the evaluation path prefers }y .
--   $$
--   That is, for all $t<N-1$: if $i_t=y$ then $g(i_t,k_t)=0$, and if $k_t=y$ then $g(i_t,k_t)=1$.
--
--   Part 3 is the observation behind Theorem 2 of the source: whether a point of class $y$ is classified correctly depends only on the decisions of the $y$-nodes it reaches, and hence only on their margins.
--
--   **Formalization Note** Classes are natural numbers $0,\dots,N-1$ (the source uses $1,\dots,N$). The node outputs for the fixed input are a Boolean function $g$ on pairs, and the list state after $t$ steps is the $t$-fold iterate of the elimination step starting from $(0,N-1)$.
-- source:
--   Platt, Cristianini and Shawe-Taylor, Large Margin DAGs for Multiclass Classification, NIPS 12 (1999), pp. 547-553, https://proceedings.neurips.cc/paper_files/paper/1999/file/4abe17a1c80cbdd2aa241b70840879de-Paper.pdf, Section 2, Definition 1 and the list-elimination description (pp. 548-549); the remark preceding Theorem 2 (p. 550)

import Mathlib

namespace FoundationsML.MultiClass

theorem ddag_list_evaluation_path (N : ℕ) (hN : 1 ≤ N) (g : ℕ → ℕ → Bool) :
    -- list state `[i, k]`; `g i k = true` means the `ik`-node eliminates class `i`,
    -- `g i k = false` means it eliminates class `k`
    let step : ℕ × ℕ → ℕ × ℕ := fun s => if g s.1 s.2 then (s.1 + 1, s.2) else (s.1, s.2 - 1)
    let st : ℕ → ℕ × ℕ := fun t => step^[t] (0, N - 1)
    -- (1) after `t ≤ N - 1` evaluations the list is the contiguous block `[i, k]` of `N - t` classes
    (∀ t ≤ N - 1, (st t).1 ≤ (st t).2 ∧ (st t).2 < N ∧ (st t).2 - (st t).1 = N - 1 - t) ∧
    -- (2) after `N - 1` evaluations a single class remains
    (st (N - 1)).1 = (st (N - 1)).2 ∧
    -- (3) the output is `y` iff every `y`-node on the evaluation path prefers `y`
    (∀ y < N, (st (N - 1)).1 = y ↔
      ∀ t < N - 1, ((st t).1 = y → g (st t).1 (st t).2 = false) ∧
        ((st t).2 = y → g (st t).1 (st t).2 = true)) := by sorry

end FoundationsML.MultiClass
