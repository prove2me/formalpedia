-- Prove2me | Theorems.hex_12.hex_e2.Thm_GlobalTheory_wittVector_isUnit_of_isUnit_coeff_zero
-- name    : GlobalTheory.wittVector_isUnit_of_isUnit_coeff_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:10.288001+00:00
-- url     : https://prove2.me/theorems/12e2c816-ef97-525d-82b3-098099788e20
-- title:
--   Global Theory: witt Vector is Unit of is Unit coeff zero
-- statement:
--   The Global Theory construction uses the witt Vector is Unit of is Unit coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMem.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TeichmullerDistinguishedSpanIsPrimeAndNotMem.lean#L9-L24

import Mathlib
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorTeichmullerIsAdicCompleteOfPerfectStatement
import Definitions.hex_7e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedRegularSequenceStatement
import Definitions.hex_56.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerDistinguishedSpanIsPrimeAndNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory

theorem GlobalTheory.wittVector_isUnit_of_isUnit_coeff_zero (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O]
    [CharP O l] [PerfectRing O l] (c : WittVector l O) (hc : IsUnit (c.coeff 0)) : IsUnit c := by sorry
