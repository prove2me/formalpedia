-- Prove2me | Theorems.hex_45.hex_ca.Thm_GlobalTheory_LFCompare_matInv_mem
-- name    : GlobalTheory.LFCompare.matInv_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:22:18.610852+00:00
-- url     : https://prove2.me/theorems/45caf668-d5f1-5602-9f28-f300fa1f2e88
-- title:
--   LFCompare: mat Inv mem
-- statement:
--   The LFCompare construction uses the mat Inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EqZeroOfMul.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/EqZeroOfMul.lean#L104-L117

import Mathlib
import Definitions.hex_65.hex_22.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPinsRec
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CoefficientSpaceWeights
import Definitions.hex_5b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLetterEquivConjugate
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Definitions.hex_8d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EqZeroOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFCompare
open Polynomial
variable (K : Type) [Field K] [CharZero K]
variable {K}

theorem GlobalTheory.LFCompare.matInv_mem {n : Type} [Fintype n] [DecidableEq n] {M : ℚ → Matrix n n K}
    (h : ∀ i j, (fun s => M s i j) ∈ ratFn K) (h0 : ∀ s, (M s).det ≠ 0) (i j : n) :
    (fun s => (M s)⁻¹ i j) ∈ ratFn K := by sorry
