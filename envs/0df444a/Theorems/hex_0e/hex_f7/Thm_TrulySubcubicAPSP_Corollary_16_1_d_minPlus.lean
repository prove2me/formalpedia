-- Prove2me | Theorems.hex_0e.hex_f7.Thm_TrulySubcubicAPSP_Corollary_16_1_d_minPlus
-- name    : TrulySubcubicAPSP.Corollary_16_1_d_minPlus
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-05T01:26:07.125117+00:00
-- url     : https://prove2.me/theorems/0ef7ff97-0ae1-5d9d-b8f8-cd77f685b79d
-- title:
--   Corollary 16.1(d) — (min,+)-product in n^{2.9945+o(1)}
-- statement:
--   For every positive rational delta there is a uniform word-RAM program computing the exact (min,+)-product of two n x n integer matrices with entries of absolute value at most n^kappa within O(n^{2.9945+delta}) steps. This is the fixed-delta rendering of the paper's n^{3-0.0055+o(1)} bound, from Corollaries 15.4 and 16.1(d).
-- source:
--   https://arxiv.org/abs/2610.17420v1, Theorem C, Corollary 15.4 and Corollary 16.1(d)

import Mathlib
import Definitions.hex_cc.hex_20.Def_TrulySubcubicAPSP_Problems

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubcubicAPSP.Corollary_16_1_d_minPlus :
    ∀ δ : Rat, 0 < δ → TrulySubcubicAPSP.MinPlusProduct.SolvedInTime (2.9945 + δ) := by
  sorry
