-- Prove2me | solution 1 for GlobalTheory.AdicColimit.IsAdicColimit.of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:58:21.586972+00:00
-- url     : https://prove2.me/submissions/d492053d-1756-4692-ad59-90cdabc70533

import Theorems.hex_c6.hex_3e.Thm_GlobalTheory_AdicColimit_thickMap_thickHom
import Theorems.hex_19.hex_b4.Thm_P2M_GlobalTheory_AdicColimit_thickHom___5333c1ca172b
import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AdicColimit
variable {R : Type} [CommRing R] (I : Ideal R)
variable {I}
namespace GlobalTheory.AdicColimit
namespace IsAdicColimit
theorem _root_.solution {T' T : Over (Spec (CommRingCat.of R))} (r : T' ≅ T) (h : IsAdicColimit I T') :
    IsAdicColimit I T := by
  intro X f hf
  obtain ⟨g, hg, hu⟩ := h X (fun e => thickHom I e r.hom ≫ f e) fun e => by
    rw [(reassoc_of% @GlobalTheory.AdicColimit.thickMap_thickHom), hf]
  refine ⟨r.inv.left ≫ g, fun e => ?_, fun g' hg' => ?_⟩
  · rw [← (reassoc_of% @P2M_GlobalTheory_AdicColimit_thickHom___5333c1ca172b), hg, ← Over.comp_left_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  · rw [← hu (r.hom.left ≫ g') fun e => by rw [← (reassoc_of% @P2M_GlobalTheory_AdicColimit_thickHom___5333c1ca172b), hg'], ← Over.comp_left_assoc, Iso.inv_hom_id]
    exact (Category.id_comp _).symm
end IsAdicColimit
end GlobalTheory.AdicColimit
