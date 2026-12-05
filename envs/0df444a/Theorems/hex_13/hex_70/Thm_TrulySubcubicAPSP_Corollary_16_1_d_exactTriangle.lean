-- Prove2me | Theorems.hex_13.hex_70.Thm_TrulySubcubicAPSP_Corollary_16_1_d_exactTriangle
-- name    : TrulySubcubicAPSP.Corollary_16_1_d_exactTriangle
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T01:25:56.176608+00:00
-- url     : https://prove2.me/theorems/13704f44-03c8-5082-8a39-9fa9db098003
-- title:
--   Corollary 16.1(d) — Exact Triangle in n^{2.9945+o(1)}
-- statement:
--   For every positive rational delta there is a uniform word-RAM program solving Exact Triangle (and its all-edges version) on n vertices per part, with integer weights of absolute value at most n^kappa, within O(n^{2.9945+delta}) steps. This is the fixed-delta rendering of the paper's n^{3-0.0055+o(1)} bound, from Corollaries 15.3 and 16.1(d).
-- source:
--   https://arxiv.org/abs/2610.17420v1, Theorem C, Corollaries 15.1, 15.2, 15.3 and 16.1(d)

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_16_1_d_exactTriangle :
    ∀ δ : Rat, 0 < δ → TrulySubcubicAPSP.ExactTriangle.SolvedInTime (2.9945 + δ) := by
  sorry
