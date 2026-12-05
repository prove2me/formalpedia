-- Prove2me | Theorems.hex_00.hex_73.Thm_TrulySubcubicAPSP_Corollary_16_1_d_apsp
-- name    : TrulySubcubicAPSP.Corollary_16_1_d_apsp
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T01:26:17.584951+00:00
-- url     : https://prove2.me/theorems/0073e308-1b9d-5510-b9a5-db979ed59e7b
-- title:
--   Corollary 16.1(d) — APSP in n^{2.9945+o(1)}
-- statement:
--   For every positive rational delta there is a uniform word-RAM program solving exact APSP on directed n-vertex graphs with integer weights of absolute value at most n^kappa and no negative-weight closed walk within O(n^{2.9945+delta}) steps. This is the fixed-delta rendering of the paper's n^{3-0.0055+o(1)} bound (Corollaries 15.4 and 16.1(d)); at delta = 0.00001 it implies the mission goal.
-- source:
--   https://arxiv.org/abs/2610.17420v1, Corollary D, Corollaries 15.4 and 16.1(d)

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_16_1_d_apsp :
    ∀ δ : Rat, 0 < δ → TrulySubcubicAPSP.APSP.SolvedInTime (2.9945 + δ) := by
  sorry
