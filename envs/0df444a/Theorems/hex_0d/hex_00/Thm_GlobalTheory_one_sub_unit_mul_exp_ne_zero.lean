-- Prove2me | Theorems.hex_0d.hex_00.Thm_GlobalTheory_one_sub_unit_mul_exp_ne_zero
-- name    : GlobalTheory.one_sub_unit_mul_exp_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:13.10547+00:00
-- url     : https://prove2.me/theorems/0d009e07-3c78-491f-ab1c-011f18f71331
-- title:
--   Global Theory: one sub unit mul exp ne zero
-- statement:
--   The Global Theory construction uses the one sub unit mul exp ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAnalyticSubOneDivOneSubUnitMulExp.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAnalyticSubOneDivOneSubUnitMulExp.lean#L7-L19

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAnalyticSubOneDivOneSubUnitMulExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.one_sub_unit_mul_exp_ne_zero (L : ℝ) (hL : 0 < L) (χ : ℂ) (hχ : ‖χ‖ = 1) (t : ℝ)
    (ht : t ≠ 0) : 1 - χ * Complex.exp (-((L : ℂ) * (t : ℂ))) ≠ 0 := by sorry
