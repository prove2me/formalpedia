-- Prove2me | solution 1 for GlobalTheory.MassLink.StabLink.inclAF_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:14:02.057485+00:00
-- url     : https://prove2.me/submissions/cea5618a-457b-40c6-9818-6b0707c08c79

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SurjectiveReductionOntoFiniteLevelGroup
import Definitions.hex_0f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLiftInThetaGroupStatement
import Definitions.hex_46.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryRationalMatrixCompatible
import Theorems.hex_66.hex_9d.Thm_Formalism_DV_GaussP_algebraMap_injective
import Theorems.hex_b2.hex_ad.Thm_GlobalTheory_ThetaReal_algebraMap_injective
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.MassLink GlobalTheory.MassLink.StabLink
open IsDedekindDomain Matrix Formalism.L2.Theta Formalism.BasicNotions.TH
namespace GlobalTheory.MassLink.StabLink
theorem _root_.solution (D : D7) :
    Function.Injective (GlobalTheoryTheory.GenusMassVolumes.inclR (F := D.host.F) (E := D.host.E) (GlobalTheoryTheory.GenusMassVolumes.AF D.host.F)) :=
  Algebra.TensorProduct.includeRight_injective (NumberField.AdeleRing.algebraMap_injective (𝓞 D.host.F) D.host.F)
end GlobalTheory.MassLink.StabLink
