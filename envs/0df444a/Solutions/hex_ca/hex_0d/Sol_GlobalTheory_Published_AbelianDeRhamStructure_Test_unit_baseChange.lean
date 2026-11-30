-- Prove2me | solution 1 for GlobalTheory.Published.AbelianDeRhamStructure.Test.unit_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:18:01.373671+00:00
-- url     : https://prove2.me/submissions/1334cf7e-62cd-4ab9-a676-4a06fd574443

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
import Definitions.hex_91.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__OfAbelianDeRham_424001a037b52c35
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_de.hex_9a.Thm_GlobalTheory_DeRham_primDR_unit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDeRhamStructure GlobalTheory.Published.AbelianDeRhamStructure.Test
variable {R : Type} [CommRing R]
namespace GlobalTheory.Published.AbelianDeRhamStructure.Test
theorem _root_.solution (R' : Type) [CommRing R'] [Algebra R R']
    (φ : (𝟙_ (Over (Sp R'))).left ⟶ (𝟙_ (Over (Sp R))).left)
    (h : IsGrpPullback (𝟙_ (Over (Sp R'))) (𝟙_ (Over (Sp R))) (spMap (algebraMap R R')) φ) :
    (AbelianDeRham.bcMor h).IsBC ∧ PrimitiveSubmodule (𝟙_ (Over (Sp R'))) =
      Submodule.span R' ((AbelianDeRham.bcMor h).pull '' (PrimitiveSubmodule (𝟙_ (Over (Sp R))))) := by
  have : Subsingleton (primDR (𝟙_ (Over (Sp R)))) :=
    ⟨fun a b ↦ (primDR_unit a).trans (primDR_unit b).symm⟩
  have : Subsingleton (primDR (𝟙_ (Over (Sp R')))) :=
    ⟨fun a b ↦ (primDR_unit a).trans (primDR_unit b).symm⟩
  exact ⟨⟨fun a b _ ↦ Subsingleton.elim a b, fun c ↦ ⟨0, Subsingleton.elim _ _⟩⟩, Subsingleton.elim _ _⟩
end GlobalTheory.Published.AbelianDeRhamStructure.Test
