-- Prove2me | solution 1 for GlobalTheory.AdmLoc.SameSS.of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:45:24.727847+00:00
-- url     : https://prove2.me/submissions/e90fe151-758e-4526-9c4f-77dfc875add0

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Theorems.hex_6b.hex_9b.Thm_GlobalTheory_AdmLoc_finiteLength_asModule
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv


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
variable {O G : Type} [CommRing O] [Group G]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O A']
  [AddCommGroup C] [Module O C] [AddCommGroup C'] [Module O C']
variable {π : Representation O G M} {π' : Representation O G M'} {α : Representation O G A}
  {α' : Representation O G A'} {γ : Representation O G C} {γ' : Representation O G C'}
namespace GlobalTheory.AdmLoc
namespace SameSS
theorem _root_.solution (h : IsFiniteLength O M) (e : M ≃ₗ[O] M') (he : ∀ g x, e (π g x) = π' g (e x)) :
    SameSS π π' :=
  SameFactors.of_equiv (finiteLength_asModule π h) (equivAsModule e he)
end SameSS
end GlobalTheory.AdmLoc
