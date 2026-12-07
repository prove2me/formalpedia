-- Prove2me | Theorems.hex_02.hex_6d.Thm_GlobalTheory_T_invertible_translate_schwartz_functional
-- name    : GlobalTheory.T.invertible_translate_schwartz_functional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:28:15.809991+00:00
-- url     : https://prove2.me/theorems/026d1eba-9dca-54be-8146-4d6759ddb0fd
-- title:
--   T: invertible translate schwartz functional
-- statement:
--   The T construction uses the invertible translate schwartz functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctionalStatement.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctionalStatement.lean#L12-L28

import Mathlib
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctional
import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctionalStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.invertible_translate_schwartz_functional : ∀ {F : Type} [Field F] [NumberField F] (v : Pl F) {a b : ℕ} (ψ : AddChar (Fv F v) ℂ), Continuous ψ → ψ ≠ 1 →
    ∀ (P : Matrix (Fin (b + 2)) (Fin (b + 2)) (Fv F v)) (Q : Matrix (Fin (a + (b + 2))) (Fin (a + (b + 2))) (Fv F v)),
    IsUnit P.det → IsUnit Q.det →
    ∀ Λ : (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v) → ℂ) → ℂ,
    (∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)), ∀ g ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)),
      Λ (f + g) = Λ f + Λ g) →
    (∀ z : ℂ, ∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)), Λ (z • f) = z * Λ f) →
    (∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)), ∀ (r : Fin (a + (b + 2)) → Fv F v) (c : Fin b → Fv F v),
      Λ (fun Z => f (Z + P * insS (0 : Matrix (Fin b) (Fin (a + b)) (Fv F v)) r c 0 * Q)) = Λ f) →
    (∀ U : Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v),
      (∀ (r : Fin (a + (b + 2)) → Fv F v) (c : Fin b → Fv F v),
        ∑ i, ∑ j, U i j * insS (0 : Matrix (Fin b) (Fin (a + b)) (Fv F v)) r c 0 i j = 0) →
      ∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)), ∀ f₁ ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)),
        (∀ Z : Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v), f₁ (P * Z * Q) = ψ (∑ i, ∑ j, U i j * Z i j) * f (P * Z * Q)) → Λ f₁ = Λ f) →
    ∃ κ : ℂ, ∀ f ∈ SB (Matrix (Fin (b + 2)) (Fin (a + (b + 2))) (Fv F v)),
      Λ f = κ * ∫ r, ∫ c, f (P * insS (0 : Matrix (Fin b) (Fin (a + b)) (Fv F v)) r c 0 * Q) ∂(haarVec v b) ∂(haarVec v (a + (b + 2))) := by sorry
