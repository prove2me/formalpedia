-- Prove2me | Theorems.hex_35.hex_9f.Thm_ChoresWMMS_life_window_active
-- name    : ChoresWMMS.life_window_active
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:53:18.755392+00:00
-- url     : https://prove2.me/theorems/359f6f86-128d-5999-ae97-6602ddfa4e57
-- title:
--   Life window: $a\in N_h \iff d_a+1\le h\le f_a$
-- statement:
--   This makes precise the sentence "Thus the life window of $a_i$ is $\Phi_i=[d_i+1,f_i]$" (Section 4.1, p. 10): an agent is active in round $h$ exactly when $h$ lies in her life window.
--
--   Let $I$ be an instance with positive weights and nonnegative costs, and let $a$ be an agent whose costs are IDO, $v_a(e_1)\ge v_a(e_2)\ge\dots\ge v_a(e_m)$. Fix any assignment of items to agents, round by round as in Algorithm 1. Let
--   $$d_a=\max\{h: v_a(e_h)>w_a\}\qquad(0\text{ if there is no such }h)$$
--   be the index of the last item that is too expensive for $a$. Let $f_a$ be the first round after which $a$'s cost is at least $3w_a$, or $m$ if this never happens. Then for every item $e_h$:
--
--   1. $v_a(e_h)\le w_a$ if and only if $h>d_a$;
--   2. $a$'s cost after the first $h-1$ rounds is below $3w_a$ if and only if $h\le f_a$;
--   3. consequently $a\in N_h$, i.e. $a$ is active in round $h$, if and only if $d_a+1\le h\le f_a$, that is, $e_h\in\Phi_a=[d_a+1,f_a]$.
--
--   The life windows $\Phi_i$ of the agents $a_i\in N'$ are the intervals whose union is shown to cover $[1,m]$ in Lemma 1.
--
--   **Formalization Note** $d_a$ is `lastAbove I a (I.w a)`, $f_a$ is `exitRound I own a`, and $N_h$ is `activeSet I own e`. Items are 0-based in Lean, so round $h$ corresponds to `e.val + 1`. Only validity and the IDO property of $v_a$ are used, not the run of Algorithm 1.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.1, p. 10: 'let d_i = argmax_h {v_i(e_h) > w_i} be the largest index of an item whose cost is greater than w_i under v_i(.), and let f_i denote the time when a_i becomes inactive. Thus the life window of a_i is Phi_i = [d_i+1, f_i].' (N_h, Algorithm 1 lines 3 and 6, p. 9).

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem life_window_active {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hV : I.Valid)
    (own : Fin m → Option (Fin n)) (a : Fin n) (hA : Antitone (I.v a)) (e : Fin m) :
    (I.v a e ≤ I.w a ↔ lastAbove I a (I.w a) < e.val + 1) ∧
    (I.cost a (bundleAfter own e.val a) < 3 * I.w a ↔ e.val + 1 ≤ exitRound I own a) ∧
    (a ∈ activeSet I own e ↔
      lastAbove I a (I.w a) < e.val + 1 ∧ e.val + 1 ≤ exitRound I own a) := by sorry

end ChoresWMMS
