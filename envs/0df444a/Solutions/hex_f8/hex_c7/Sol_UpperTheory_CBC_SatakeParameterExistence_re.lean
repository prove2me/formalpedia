-- Prove2me | solution 1 for UpperTheory.CBC.SatakeParameterExistence.re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:28:09.979745+00:00
-- url     : https://prove2.me/submissions/6903bdb9-c578-43c0-9d4b-03dd8264842d

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_89.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HeckeAdjoints_SatLocFree
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGLLocalComponentsEventuallySatake
import Definitions.hex_23.hex_02.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_P_SSatEx
import Theorems.hex_d5.hex_66.Thm_UpperTheory_V_Af_Gk_satAE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SatakeParameterExistence
namespace UpperTheory.CBC.SatakeParameterExistence
theorem _root_.solution {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) (π : UpperTheory.V.TR.CuspSub F n) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∃ B, π.HasSat v B :=
  UpperTheory.V.Af.Gk.satAE F n π
end UpperTheory.CBC.SatakeParameterExistence
