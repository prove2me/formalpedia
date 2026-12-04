-- Prove2me | Theorems.hex_0c.hex_99.Thm_GlobalTheory_T_bcris_exists_tPow_mul_theta_ne_zero
-- name    : GlobalTheory.T.bcris_exists_tPow_mul_theta_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:46:04.813693+00:00
-- url     : https://prove2.me/theorems/0c9969ba-9d71-5b5e-a778-a9198066ef25
-- title:
--   T: bcris exists t Pow mul theta ne zero
-- statement:
--   The T construction uses the bcris exists t Pow mul theta ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisExistsTPowMulThetaNeZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisExistsTPowMulThetaNeZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_14.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisExistsTPowMulThetaNeZero
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisExistsTPowMulThetaNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bcris_exists_tPow_mul_theta_ne_zero : ∀ (l : ℕ) [Fact l.Prime] (C : Core l) (b : Per.Bcris l), b ≠ 0 → ∃ (m n : ℕ) (b' : Per.Bcris l) (y : Per.BdRp l), b * C.tB ^ m = C.tB ^ n * b' ∧ C.ι b' = algebraMap (Per.BdRp l) (Per.BdR l) y ∧ Per.θD l y ≠ 0 := by sorry
