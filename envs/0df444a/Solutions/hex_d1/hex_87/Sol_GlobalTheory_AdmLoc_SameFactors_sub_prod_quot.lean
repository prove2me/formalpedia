-- Prove2me | solution 1 for GlobalTheory.AdmLoc.SameFactors.sub_prod_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:45.823397+00:00
-- url     : https://prove2.me/submissions/639410cb-3f94-4988-812d-7a1e8f704262

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Theorems.hex_f5.hex_fb.Thm_GlobalTheory_AdmLoc_SameFactors_of_exact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {R : Type} [Ring R]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']
namespace GlobalTheory.AdmLoc
namespace SameFactors
theorem _root_.solution (h : IsFiniteLength R M) (S : Submodule R M) :
    SameFactors R M (↥S × (M ⧸ S)) :=
  SameFactors.of_exact S.subtype_injective S.mkQ_surjective (LinearMap.exact_subtype_mkQ S) h
end SameFactors
end GlobalTheory.AdmLoc
