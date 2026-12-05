-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatCentral.fA_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:39:30.899694+00:00
-- url     : https://prove2.me/submissions/5ba95a7b-c5c6-4666-85ea-14ae6092a28f

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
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
theorem solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v u w : Fin n → AE F E) (a : AE F E) :
    fA σ J (v - a • u) w = fA σ J v w - a * fA σ J u w := by
  simp [fA, sub_dotProduct, smul_dotProduct]
