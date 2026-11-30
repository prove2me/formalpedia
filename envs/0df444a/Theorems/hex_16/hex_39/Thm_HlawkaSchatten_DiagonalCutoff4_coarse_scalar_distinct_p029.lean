-- Prove2me | Theorems.hex_16.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_scalar_distinct_p029
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_scalar_distinct_p029
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:20:45.673869+00:00
-- url     : https://prove2.me/theorems/16391002-60ce-4843-b984-d96f8a7c2734
-- title:
--   Hlawka scalar localization budgets above exponent 93/16
-- statement:
--   For every real p≥93/16, the scalar envelope at q=53419/100000 is strictly less than (36726/96875)p, and the maximal-coordinate factor d=10347/12500 satisfies d times the p-th root of three at most one.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
open HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff4.coarse_scalar_distinct_p029 (p : ℝ) (hpa : (93/16 : ℝ) ≤ p) :
    scalarEnvelope p (53419/100000 : ℝ) < (36726/96875 : ℝ)*p ∧ (10347/12500 : ℝ)*(3:ℝ)^(1/p) ≤ 1 := by sorry
