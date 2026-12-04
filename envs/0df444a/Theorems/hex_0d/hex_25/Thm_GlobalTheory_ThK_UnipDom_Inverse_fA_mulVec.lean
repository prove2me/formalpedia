-- Prove2me | Theorems.hex_0d.hex_25.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_mulVec
-- name    : GlobalTheory.ThK.UnipDom.Inverse.fA_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:09:03.003938+00:00
-- url     : https://prove2.me/theorems/0d253c68-3713-590c-9b9f-df8cf8bb1981
-- title:
--   Inverse: f A mul Vec
-- statement:
--   The Inverse construction uses the f A mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinatesInverse.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordinatesInverse.lean#L36-L42

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.UnipDom.Inverse.fA_mulVec (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (g : UA σ J) (v w : Fin n → AE F E) :
    fA σ J (mat g *ᵥ v) (mat g *ᵥ w) = fA σ J v w := by sorry
