-- Prove2me | Theorems.hex_21.hex_dc.Thm_ChoresWMMS_wmms_large_items_count
-- name    : ChoresWMMS.wmms_large_items_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:40:36.292105+00:00
-- url     : https://prove2.me/theorems/21dccb6a-435a-588e-b647-86def550d727
-- title:
--   At most $\sum_j(\lceil w_j/w_i\rceil-1)$ chores cost more than $\mathrm{WMMS}_i$
-- statement:
--   Only few chores can be costlier than an agent's weighted maximin share.
--
--   Let $I$ be a valid instance of weighted chore allocation: agents $N$ with positive weights $w_j$, a finite set $M$ of chores, and nonnegative additive costs $v_i$. Fix an agent $a_i$ and write $\mathrm{WMMS}_i$ for her weighted maximin share. Then the number of chores whose cost to $a_i$ exceeds $\mathrm{WMMS}_i$ satisfies
--   $$
--   \bigl|\{\,e\in M : v_i(e)>\mathrm{WMMS}_i\,\}\bigr| \;\le\; \sum_{j\in N}\Bigl(\Bigl\lceil \frac{w_j}{w_i}\Bigr\rceil-1\Bigr).
--   $$
--
--   The reason is that in an allocation $(A_j)_j$ attaining $\mathrm{WMMS}_i$, each bundle satisfies $v_i(A_j)\le \tfrac{w_j}{w_i}\mathrm{WMMS}_i$, so bundle $A_j$ can hold fewer than $w_j/w_i$ such chores. Agents with $w_j\le w_i$ contribute $0$.
--
--   This is the counting fact behind the index bound of Wang, Li and Lu [35], quoted in Section 2.2 of the source. With weights sorted $w_1\ge\dots\ge w_n$ and items in decreasing order of value (an IDO instance), every item after position $\lfloor w_1/w_{i+1}\rfloor+\dots+\lfloor w_i/w_{i+1}\rfloor$ costs agent $a_{i+1}$ at most $\mathrm{WMMS}_{i+1}$. The bound above implies that statement, because $\lceil x\rceil-1\le\lfloor x\rfloor$ for all $x$ and the terms with $w_j\le w_{i+1}$ vanish.
--
--   **Formalization Note** No ordering of agents or items is assumed. The count is stated directly as the cardinality of the set of chores whose cost exceeds $\mathrm{WMMS}_i$, and the ceiling is the natural-number ceiling `⌈·⌉₊` with truncated subtraction.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 2.2 Technical Overview, p. 6: 'Wang et al. [35] proved that, for all 1 ≤ i < n, each item after the index ⌊w1/w_{i+1}⌋ + ··· + ⌊wi/w_{i+1}⌋ has value no more than WMMS_i for agent a_i' (reference [35]: Wang, Li, Lu, Improved approximation of weighted MMS fair allocation for indivisible chores).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem wmms_large_items_count {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hI : I.Valid) (i : N) :
    (univ.filter (fun e => WMMS I i < I.v i e)).card ≤ ∑ j, (⌈I.w j / I.w i⌉₊ - 1) := by sorry

end ChoresWMMS
