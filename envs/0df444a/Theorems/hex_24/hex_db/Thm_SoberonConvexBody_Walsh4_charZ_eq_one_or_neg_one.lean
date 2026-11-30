-- Prove2me | Theorems.hex_24.hex_db.Thm_SoberonConvexBody_Walsh4_charZ_eq_one_or_neg_one
-- name    : SoberonConvexBody.Walsh4.charZ_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:17.443728+00:00
-- url     : https://prove2.me/theorems/24db31da-27b0-53fe-aed4-2f64ded5d53a
-- title:
--   Walsh4: char Z eq one or neg one
-- statement:
--   Integer-valued Walsh characters are always `+1` or `-1`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L41-L43
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L41-L43

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.charZ_eq_one_or_neg_one :
    ∀ I : Index, ∀ s : Pattern, charZ I s = 1 ∨ charZ I s = -1 := by sorry
