-- Prove2me | Theorems.hex_02.hex_49.Thm_AgnosticTNS_Aux_T48_realisable_parameters
-- name    : AgnosticTNS.Aux.T48.realisable_parameters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:26:37.548345+00:00
-- url     : https://prove2.me/theorems/024961e0-5d13-55b4-8e65-e995dc300757
-- title:
--   Parameters in Theorem 4.8: $\tilde\mu_t\ge1/2$, union bound, $r_id^{a_i}\le d^{a_i+q_i}$ (4.76)–(4.79)
-- statement:
--   These are the parameter facts in the proof of Theorem 4.8 of Caro–McHugh–Strelchuk (tomography using a learning sequence).
--
--   Let $L\ge1$ be the length of the learning sequence, $0<\epsilon\le1$, $\delta>0$, and set the per-step accuracy $\eta=\epsilon^2/(128L)$ as in (4.76). Then:
--
--   1. (4.77) the lower estimates for the success probabilities satisfy
--   $$
--   \tilde\mu_t=1-2t\eta\ \ge\ \tfrac12\qquad\text{for all }t\le L,
--   $$
--   so the dependence on the success probability in Corollary 2.7 contributes only a constant factor;
--   2. assigning failure probability $\delta/(2L)$ to each of the at most $L+1$ tomography calls gives total failure probability at most $(L+1)\,\delta/(2L)\le\delta$, since $L+1\le2L$;
--   3. (4.79) if $r_i\le d^{q_i}$, then $r_i\,d^{a_i}\le d^{a_i+q_i}$; taking the maximum over $i$ turns (4.73) into (4.74).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), proof of Theorem 4.8, Eqs. (4.76), (4.77), (4.79), p.37

import Mathlib

namespace AgnosticTNS.Aux.T48

theorem realisable_parameters (L : ℕ) (hL : 1 ≤ L) (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    (∀ t : ℕ, t ≤ L → 1 / 2 ≤ 1 - 2 * t * (ε ^ 2 / (128 * L))) ∧
    ((L + 1 : ℝ) * (δ / (2 * L)) ≤ δ) ∧
    (∀ (d r a q : ℕ), r ≤ d ^ q → r * d ^ a ≤ d ^ (a + q)) := by sorry

end AgnosticTNS.Aux.T48
