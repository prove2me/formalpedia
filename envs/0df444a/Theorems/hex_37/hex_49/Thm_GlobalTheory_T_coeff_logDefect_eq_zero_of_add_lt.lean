-- Prove2me | Theorems.hex_37.hex_49.Thm_GlobalTheory_T_coeff_logDefect_eq_zero_of_add_lt
-- name    : GlobalTheory.T.coeff_logDefect_eq_zero_of_add_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:41:41.367825+00:00
-- url     : https://prove2.me/theorems/3749cec0-29c1-5a4f-ae2f-185bf2827398
-- title:
--   T: coeff log Defect eq zero of add lt
-- statement:
--   The T construction uses the coeff log Defect eq zero of add lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogDefectCoeffEqZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogDefectCoeffEqZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogDefectCoeffEqZero
import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_da.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogDefectCoeffEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_logDefect_eq_zero_of_add_lt : ∀ (n i j : ℕ), i + j < n → MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (GlobalTheory.LogU.logDefect n) = 0 := by sorry
