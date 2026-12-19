-- Prove2me | Theorems.hex_21.hex_a2.Thm_ChoresWMMS_slot_layout
-- name    : ChoresWMMS.slot_layout
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:52:33.075239+00:00
-- url     : https://prove2.me/theorems/21a23c70-d0e8-538f-97c3-0ed02f55634b
-- title:
--   Unit-slot layout: $\lceil S\rceil$ slots, all full except possibly the last
-- statement:
--   Laying a fractional mass into unit slots: every slot is full except possibly the last.
--
--   Let $S\ge0$ be the total fractional mass of an agent, and let $q=\lceil S\rceil$ be the number of unit slots (Algorithm 1, line 15). Laying the mass consecutively into the slots $0,1,\dots,q-1$, slot $s$ receives
--   $$
--   F_s(S)=\min\{\max\{S-s,0\},\,1\}.
--   $$
--   Then:
--
--   1. the slots receive the whole mass: $\sum_{s=0}^{q-1}F_s(S)=S$;
--   2. every slot except possibly the last is full: $F_s(S)=1$ for $s+1<q$;
--   3. every slot receives a positive amount: $F_s(S)>0$ for $s<q$.
--
--   This is the slot construction in the proof of the additive assignment rounding (Lemma 4.9) and in Phase IV of Algorithm 1: the fractional masses $x_{ih}$ of agent $i$, sorted by nonincreasing cost, are laid consecutively into slots of mass at most one. Fullness of the preceding slot is what lets each matched chore be charged to it.
--
--   **Formalization Note** Slots are 0-indexed; $\lceil S\rceil$ is the natural-number ceiling `⌈S⌉₊`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Algorithm 1 lines 15-17, p. 6 ('Let q_i ← ⌈∑_h x_ih⌉. Create q_i slots of unit capacity. Place fractional chore masses x_ih consecutively into these slots'), and proof of Lemma 4.9, p. 10: 'lay these masses consecutively into slots of mass at most one ... Every slot is full, except possibly the last.'

import Mathlib

namespace ChoresWMMS

open Finset

theorem slot_layout (S : ℝ) (hS : 0 ≤ S) :
    ∑ s ∈ range ⌈S⌉₊, min (max (S - s) 0) 1 = S ∧
    (∀ s : ℕ, s + 1 < ⌈S⌉₊ → min (max (S - s) 0) 1 = 1) ∧
    (∀ s : ℕ, s < ⌈S⌉₊ → 0 < min (max (S - s) 0) 1) := by sorry

end ChoresWMMS
