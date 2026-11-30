-- Prove2me | solution 1 for GlobalTheory.AdicColimit.thickMap_thickHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:41:44.721094+00:00
-- url     : https://prove2.me/submissions/c02f913a-ac52-42ca-87c5-6198683b8f12

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_77.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsAdicColimitOfFactor
import Theorems.hex_30.hex_c3.Thm_P2M_GlobalTheory_AdicColimit_thickMap___b1d818a36ff7
import Theorems.hex_19.hex_b4.Thm_P2M_GlobalTheory_AdicColimit_thickHom___5333c1ca172b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.AdicColimit.thickMap_ι
attribute [reassoc] GlobalTheory.AdicColimit.thickHom_ι

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AdicColimit
variable {R : Type} [CommRing R] (I : Ideal R)
namespace GlobalTheory.AdicColimit
theorem _root_.solution (e : ℕ) {T' T : Over (Spec (CommRingCat.of R))} (r : T' ⟶ T) :
    thickMap R I e T' ≫ thickHom I (e + 1) r = thickHom I e r ≫ thickMap R I e T := by
  rw [← cancel_mono (thickι I (e + 1) T), Category.assoc, Category.assoc, thickHom_ι, thickMap_ι,
    thickMap_ι_assoc, thickHom_ι]
end GlobalTheory.AdicColimit
