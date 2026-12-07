-- Prove2me | Theorems.hex_3f.hex_d1.Thm_GlobalTheory_ShiftAdapted_form_col
-- name    : GlobalTheory.ShiftAdapted.form_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:41:07.534367+00:00
-- url     : https://prove2.me/theorems/3fd1dd88-2c5c-553b-ac5b-37e14e4d75d2
-- title:
--   Shift Adapted: form col
-- statement:
--   The Shift Adapted construction uses the form col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleFifthForm.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeBTripleFifthForm.lean#L50-L54

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_83.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleHypothesisFormStatement
import Definitions.hex_79.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBFlipShifted
import Definitions.hex_3e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplit
import Definitions.hex_46.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFifthForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
noncomputable section
open GlobalTheory GlobalTheory.ShiftAdapted
open GlobalTheory.PlaneBasis GlobalTheory.ShiftCoords
open GlobalTheory.FlipMatch (coX coY pairM)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ShiftAdapted.form_col {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E) (ι : Matrix (Fin n) (Fin n₁) E) (z : Fin n → E)
    (hz : ∀ u, form σ J (ι *ᵥ u) z = 0) (k : Fin n₁) : form σ J (fun r => ι r k) z = 0 := by sorry
