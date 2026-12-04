-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_coindDualCompactMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:34.460916+00:00
-- url     : https://prove2.me/submissions/74e18f46-4ff4-4570-a39c-38f500690cf8

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Theorems.hex_f4.hex_e3.Thm_GroundTheory_ProfCoh_bijective_compactCohomologyResMap_of_comp_eq_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
variable {D}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hD : ∀ d : D, n • d = 0) (U : OpenSubgroup G) (s : ℕ) :
    Function.Bijective (coindDualCompactMap φ hD U s) := by
  have h1 := bijective_compactCohomologyResMap_of_comp_eq_id (mackeyFamily U φ)
    (zmodDualIso n (Rep.res (U : Subgroup G).subtype D) hD).hom
    (zmodDualIso n (Rep.res (U : Subgroup G).subtype D) hD).inv (Iso.hom_inv_id _)
    (Iso.inv_hom_id _) s
  have h2 : Function.Bijective (mackeyCompactCohomologyIso U φ
      (dualRep (Rep.res (U : Subgroup G).subtype D) (zmodRep.{u} (U : Subgroup G) n)) s).hom.hom :=
    Function.bijective_iff_has_inverse.2 ⟨(mackeyCompactCohomologyIso U φ _ s).inv.hom,
      fun w => hom_apply_hom_apply_of_comp_eq (mackeyCompactCohomologyIso U φ _ s).hom_inv_id w,
      fun w => hom_apply_hom_apply_of_comp_eq (mackeyCompactCohomologyIso U φ _ s).inv_hom_id w⟩
  have h3 := bijective_compactCohomologyResMap_of_comp_eq_id φ
    (coindDualInv (U : Subgroup G) (ULift.{u} (ZMod n)) D)
    (coindDualHom (U : Subgroup G) (ULift.{u} (ZMod n)) D)
    (coindDualInv_comp_coindDualHom _ _ _) (coindDualHom_comp_coindDualInv _ _ _) s
  exact h1.comp (h2.comp h3)
end GroundTheory.ProfCoh
