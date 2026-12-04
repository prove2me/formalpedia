-- Prove2me | solution 1 for GlobalTheory.HeisKeepF.symplOHF_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:23:40.551771+00:00
-- url     : https://prove2.me/submissions/ddd5645a-d4ce-44a2-baa9-6e065d580d89

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_ea.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtOfContinuousRealToComplexExponential
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_20.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFPreservesIsThetaFunction
import Theorems.hex_c5.hex_49.Thm_GlobalTheory_HeisKeepF_symplOHF_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory
open GlobalTheory GlobalTheory.HeisKeepF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] GlobalTheory.HeisKeepF.modTopAEF
attribute [local instance] GlobalTheory.HeisKeepF.topRingAEF
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E)
namespace GlobalTheory.HeisKeepF
theorem _root_.solution (y : WOF F E nS nT) : symplOHF σ JS JT xi0 y 0 = 0 := by
  have := symplOHF_smul_right σ JS JT xi0 0 y 0
  rwa [zero_smul, zero_mul] at this
end GlobalTheory.HeisKeepF
