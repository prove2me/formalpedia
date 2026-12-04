-- Prove2me | Theorems.hex_09.hex_04.Thm_GlobalTheory_T_acris_eq_zero_or_eq_zero_of_mul_eq_zero
-- name    : GlobalTheory.T.acris_eq_zero_or_eq_zero_of_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:20:27.871496+00:00
-- url     : https://prove2.me/theorems/09048f25-c8de-5942-8acb-4c1e5f49add1
-- title:
--   T: acris eq zero or eq zero of mul eq zero
-- statement:
--   The T construction uses the acris eq zero or eq zero of mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisMulEqZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisMulEqZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6d.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisMulEqZero
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_85.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisMulEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.acris_eq_zero_or_eq_zero_of_mul_eq_zero : ∀ (l : ℕ) [Fact l.Prime] (x y : Formalism.Per.Acris l), x * y = 0 → x = 0 ∨ y = 0 := by sorry
