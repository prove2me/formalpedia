-- Prove2me | solution 1 for GlobalTheory.isReduced_of_isRegularRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:56:56.848933+00:00
-- url     : https://prove2.me/submissions/470ccc32-e3e5-4f10-aaab-bd10419d6e0e

import Mathlib
import Definitions.hex_30.hex_2c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RegDom
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingEssFiniteTypeInt
import Definitions.hex_9b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsReducedOfField
import Theorems.hex_49.hex_59.Thm_GlobalTheory_isDomain_of_isRegularLocalRing
import Theorems.hex_4b.hex_a2.Thm_ReciprocityTheory_AnForm_R_isDomain_of_isRegularLocalRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (R : Type) [CommRing R] [IsRegularRing R] : IsReduced R :=
  isReduced_ofLocalizationMaximal R fun P _ => by
    haveI := ReciprocityTheory.AnForm.R.isDomain_of_isRegularLocalRing (R := Localization.AtPrime P)
    infer_instance
end GlobalTheory
