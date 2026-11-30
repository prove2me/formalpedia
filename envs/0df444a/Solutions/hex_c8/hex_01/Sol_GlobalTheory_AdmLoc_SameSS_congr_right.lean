-- Prove2me | solution 1 for GlobalTheory.AdmLoc.SameSS.congr_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:45:18.495327+00:00
-- url     : https://prove2.me/submissions/be04dcf5-5c1b-489f-9ca1-3f243c1e5443

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Theorems.hex_62.hex_15.Thm_GlobalTheory_AdmLoc_SameSS_refl
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_AdmLoc_SameSS_congr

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
theorem _root_.solution (h : SameSS π α) (e : A ≃ₗ[O] C) (he : ∀ g x, e (α g x) = γ g (e x)) : SameSS π γ :=
  h.congr (LinearEquiv.refl O M) (fun _ _ => rfl) e he
end SameSS
end GlobalTheory.AdmLoc
