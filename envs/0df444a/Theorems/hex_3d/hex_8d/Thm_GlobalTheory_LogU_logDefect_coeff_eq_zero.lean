-- Prove2me | Theorems.hex_3d.hex_8d.Thm_GlobalTheory_LogU_logDefect_coeff_eq_zero
-- name    : GlobalTheory.LogU.logDefect_coeff_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:17.002734+00:00
-- url     : https://prove2.me/theorems/3d8daa9a-0808-5800-9920-20ba7d8bf750
-- title:
--   Log U: log Defect coeff eq zero
-- statement:
--   The Log U construction uses the log Defect coeff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogDefectCoeffEqZero.lean#L10-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LogDefectCoeffEqZero.lean#L10-L43

import Mathlib
import Definitions.hex_11.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalLogDefect
import Definitions.hex_37.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddMulDerivativeTrunc
import Definitions.hex_0b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LogDefectCoeffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LogU
open GlobalTheory GlobalTheory.LogU
open MvPolynomial

theorem GlobalTheory.LogU.logDefect_coeff_eq_zero : ∀ (n i j : ℕ), i + j < n →
    MvPolynomial.coeff (Finsupp.single 0 i + Finsupp.single 1 j) (GlobalTheory.LogU.logDefect n) = 0 := by sorry
