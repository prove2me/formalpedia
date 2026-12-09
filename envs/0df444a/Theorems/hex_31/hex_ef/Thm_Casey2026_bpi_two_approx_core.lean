-- Prove2me | Theorems.hex_31.hex_ef.Thm_Casey2026_bpi_two_approx_core
-- name    : Casey2026.bpi_two_approx_core
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:52:19.10699+00:00
-- url     : https://prove2.me/theorems/31efbbe8-94d6-55a6-a948-07e4e91c3ab0
-- title:
--   BPI gives a 2-approximation of Core
-- statement:
--   If $W$ satisfies BPI, then for every nonempty $S\subseteq N$ and $T\subseteq C$ with $|S|\ge|T|\,n/k$ some $i\in S$ has $|A_i\cap T|\le2|A_i\cap W|$.
-- source:
--   M. M. Casey, Two Paths to Core+, arXiv:2612.06283v1 (2026), Section 2.2 (result of Peters and Skowron)

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

namespace Casey2026

theorem bpi_two_approx_core {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] (E : Election V C) {W : Finset C} (h : BPI E W)
    {S : Finset V} {T : Finset C} (hS : S.Nonempty) (hsize : (T.card : ℚ) * quota E ≤ S.card) :
    ∃ i ∈ S, (E.approves i ∩ T).card ≤ 2 * sat E W i := by sorry

end Casey2026
