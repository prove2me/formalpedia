-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.RatCentral.fA_incV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:23:50.433929+00:00
-- url     : https://prove2.me/submissions/48ccd978-91ad-4f92-b444-031496afd9f8

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Theorems.hex_df.hex_cc.Thm_GlobalTheory_ThK_UnipDom_Additive_fA_incV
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (a b : Fin n → E) :
    fA σ J (incV F a) (incV F b) = inclR (F := F) (AF F) (form σ J a b) := by
  first
  | exact (GlobalTheory.ThK.UnipDom.Additive.fA_incV σ J a b)
  | (intros; exact (GlobalTheory.ThK.UnipDom.Additive.fA_incV σ J a b))
  | (apply GlobalTheory.ThK.UnipDom.Additive.fA_incV <;> first | assumption | infer_instance)
