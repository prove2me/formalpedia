-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatCentral.fA_incV_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:50:31.830582+00:00
-- url     : https://prove2.me/submissions/dbf16dca-2ae7-4d4b-a126-373d89026bc2

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Theorems.hex_4a.hex_05.Thm_GlobalTheory_ThK_UnipDom_RatCentral_cA_inclR
import Theorems.hex_9e.hex_63.Thm_GlobalTheory_ThK_UnipDom_RatCentral_incM_mulVec_incV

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
namespace GlobalTheory.ThK.UnipDom.RatCentral
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (w : Fin n → AE F E) (x : Fin n → E) :
    fA σ J w (incV F x) = w ⬝ᵥ incV F (vc σ J x) := by
  have : (fun i => cA σ (incV F x i)) = incV F (fun i => σ (x i)) := by
    funext i; exact cA_inclR σ (x i)
  rw [fA, this, incM_mulVec_incV]; rfl
end GlobalTheory.ThK.UnipDom.RatCentral
