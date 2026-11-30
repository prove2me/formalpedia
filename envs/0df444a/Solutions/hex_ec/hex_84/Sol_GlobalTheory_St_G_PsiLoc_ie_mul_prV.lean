-- Prove2me | solution 1 for GlobalTheory.St.G.PsiLoc.ie_mul_prV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:04.087129+00:00
-- url     : https://prove2.me/submissions/14558bfe-aa11-4bde-965c-8eb7c7016398

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_7a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrime
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp
import Theorems.hex_b2.hex_ae.Thm_Formalism_UG_P_afsplit_eps_mul_IE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.PsiLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.St.G.PsiLoc
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (a : E ⊗[F] v.adicCompletion F) (y : E ⊗[F] Ad F) :
    Formalism.UG.P.afsplitIE v (a * prV (E := E) v y) = Formalism.UG.P.afsplitIE v a * y := by
  rw [map_mul, Formalism.UG.P.afsplit_decomp, ← mul_assoc, mul_comm (Formalism.UG.P.afsplitIE v a),
    Formalism.UG.P.afsplit_eps_mul_IE]
end GlobalTheory.St.G.PsiLoc
