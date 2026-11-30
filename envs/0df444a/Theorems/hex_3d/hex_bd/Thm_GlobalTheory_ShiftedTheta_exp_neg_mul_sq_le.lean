-- Prove2me | Theorems.hex_3d.hex_bd.Thm_GlobalTheory_ShiftedTheta_exp_neg_mul_sq_le
-- name    : GlobalTheory.ShiftedTheta.exp_neg_mul_sq_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:45:47.02492+00:00
-- url     : https://prove2.me/theorems/3dbd7a19-18c6-4932-8c31-4d6f47f2d0f9
-- title:
--   Shifted Theta: exp neg mul sq le
-- statement:
--   The Shifted Theta construction uses the exp neg mul sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SummableExpNegMulSq.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SummableExpNegMulSq.lean#L23-L35

import Mathlib
import Definitions.hex_54.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SummableExpNegMulSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ShiftedTheta

theorem GlobalTheory.ShiftedTheta.exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) {n : ℤ} (hn : n ≠ 0) :
    Real.exp (-(c * (n : ℝ) ^ 2)) ≤ 2 / c ^ 2 * (1 / (n : ℝ) ^ 2) := by sorry
