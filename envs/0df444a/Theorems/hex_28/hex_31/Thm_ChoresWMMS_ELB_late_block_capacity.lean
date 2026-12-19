-- Prove2me | Theorems.hex_28.hex_31.Thm_ChoresWMMS_ELB_late_block_capacity
-- name    : ChoresWMMS.ELB.late_block_capacity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:42:26.540836+00:00
-- url     : https://prove2.me/theorems/2831aa13-68f7-5fc1-8b2a-97be7e35ee2c
-- title:
--   Late-block capacity $qW\le Wg^{d}$ ($d\ge t-3$) and $q\le t/3$ (Lemma 5.5)
-- statement:
--   Late blocks fit one chore per bin in their own group (proof of Lemma 5.5).
--
--   Let $t\ge4$, $g=1+1/t$ and $q=g^{t-3}$. Then:
--
--   1. for every $W\ge0$ and every integer $d\ge t-3$,
--   $$
--   q\,W\;\le\;W g^{d};
--   $$
--   2. for every integer $j\ge t-1$, $q\le g^{j-2}$;
--   3. $q\le t/3$.
--
--   In the lower-bound instance $I_{t,K}$ the group weights are $W_j=W_i g^{j-i}$ and, for the root's row, $W_j=g^{j-2}$. Item 1 with $W=W_i$ and $d=j-i$ is the step "for every remaining block $j\ge i+t-3$, we have $W_j=W_ig^{j-i}\ge qW_i=a_i$": each such block fits one chore per bin of its own, still unused group. Item 2 is the corresponding root step "for $j\ge t-1$, $W_j=g^{j-2}\ge q$". Item 3 lets the first root item, of scaled size $q$, fit in the root bin of capacity $t$.
--
--   **Formalization Note** $g$ and $q$ are the definitions `ChoresWMMS.ELB.g` and `ChoresWMMS.ELB.q`; natural-number subtraction is used for $j-2$ (with $j\ge t-1\ge3$).
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5.2, proof of Lemma 5.5, p. 13: 'For every remaining block j ≥ i + t − 3, we have W_j = W_i g^{j−i} ≥ q W_i = a_i' and 'Put the first item, of scaled size q ≤ t/3, in the sole root bin of capacity t ... For j ≥ t − 1, W_j = g^{j−2} ≥ q'; Lemma 5.3, p. 12: 'In particular, q ≤ t/3'

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound

namespace ChoresWMMS.ELB

open Finset

theorem late_block_capacity (t : ℕ) (ht : 4 ≤ t) :
    (∀ (W : ℝ), 0 ≤ W → ∀ d : ℕ, t - 3 ≤ d → q t * W ≤ W * g t ^ d) ∧
    (∀ j : ℕ, t - 1 ≤ j → q t ≤ g t ^ (j - 2)) ∧
    q t ≤ (t : ℝ) / 3 := by sorry

end ChoresWMMS.ELB
