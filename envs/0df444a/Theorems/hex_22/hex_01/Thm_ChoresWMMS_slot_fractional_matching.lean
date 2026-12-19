-- Prove2me | Theorems.hex_22.hex_01.Thm_ChoresWMMS_slot_fractional_matching
-- name    : ChoresWMMS.slot_fractional_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:59:35.364337+00:00
-- url     : https://prove2.me/theorems/2201afe4-3d88-5f65-b3b1-c3389f4b879e
-- title:
--   Slot layout is a fractional matching saturating every chore (Lemma 4.9)
-- statement:
--   The slot layout of the additive assignment rounding is a fractional matching that saturates every chore.
--
--   Let chores $0,\dots,n-1$ have fractional masses $x_k\ge0$, laid consecutively on the line: chore $k$ occupies $[X_k,X_{k+1})$ with $X_k=\sum_{j<k}x_j$. Unit slot $s$ is $[s,s+1)$, and chore $k$ places the portion
--   $$
--   y_{ks}=F_s(X_{k+1})-F_s(X_k),\qquad F_s(z)=\min\{\max\{z-s,0\},1\},
--   $$
--   into slot $s$. Let $q$ be a number of slots with $X_n\le q$ (for instance $q=\lceil X_n\rceil$). Then:
--
--   1. every chore is fully distributed over the slots: $\sum_{s<q}y_{ks}=x_k$ for each $k<n$;
--   2. every slot receives total mass at most one: $\sum_{k<n}y_{ks}\le1$;
--   3. all portions are nonnegative: $y_{ks}\ge0$.
--
--   This is the claim in the proof of Lemma 4.9 that "each chore has total fractional mass one over its incident slots, and each slot has total incident fractional mass at most one. This is a fractional matching saturating every chore" (for an agent's portion of a chore, $x_k=x_{ih}$). Integrality of bipartite matching then yields an integral matching that covers every chore.
--
--   **Formalization Note** Chores and slots are indexed by natural numbers from $0$; $X$ and $F$ are given by their defining equations as hypotheses.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Lemma 4.9, p. 10: 'Each chore has total fractional mass one over its incident slots, and each slot has total incident fractional mass at most one. This is a fractional matching saturating every chore.'

import Mathlib

namespace ChoresWMMS

open Finset

theorem slot_fractional_matching (n q : ℕ) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k)
    (X : ℕ → ℝ) (hXdef : ∀ k, X k = ∑ j ∈ range k, x j)
    (F : ℕ → ℝ → ℝ) (hFdef : ∀ s z, F s z = min (max (z - s) 0) 1)
    (hq : X n ≤ q) :
    (∀ k, k < n → ∑ s ∈ range q, (F s (X (k + 1)) - F s (X k)) = x k) ∧
    (∀ s, ∑ k ∈ range n, (F s (X (k + 1)) - F s (X k)) ≤ 1) ∧
    (∀ k s, 0 ≤ F s (X (k + 1)) - F s (X k)) := by sorry

end ChoresWMMS
