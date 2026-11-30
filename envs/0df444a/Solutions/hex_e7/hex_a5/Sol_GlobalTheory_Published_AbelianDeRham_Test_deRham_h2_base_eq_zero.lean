-- Prove2me | solution 1 for GlobalTheory.Published.AbelianDeRham.Test.deRham_h2_base_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:50.458298+00:00
-- url     : https://prove2.me/submissions/5e5309ec-3a08-4ab5-b02b-2e308abef01c

import Mathlib
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
import Theorems.hex_13.hex_93.Thm_GlobalTheory_Published_AbelianDeRham_Test_commAlgFunctorCohomologyTwo_eq_zero_of_isInitial
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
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
open CategoryTheory AlgebraicGeometry MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDeRham GlobalTheory.Published.AbelianDeRham.Test
variable (R : Type) [CommRing R]
namespace GlobalTheory.Published.AbelianDeRham.Test
theorem _root_.solution {X : Scheme.{0}} (s : X ⟶ Sp R) [IsIso s] (c : SecondDeRham s) : c = 0 := by
  have hx : inv s ≫ s = spMap (algebraMap R R) := by
    rw [IsIso.inv_hom_id]; exact (Cris.spMap_id R).symm
  refine commAlgFunctorCohomologyTwo_eq_zero_of_isInitial _ (T₀ := Thick.triv R (inv s) hx)
    (Limits.IsInitial.ofUniqueHom (fun T ↦ Thick.trivHom (Algebra.ofId R T.B) ?_) fun T m ↦ ?_) c
  · rw [IsIso.comp_inv_eq]; exact T.w.symm
  · exact Thick.hom_ext fun b ↦ (m.φ.commutes b).trans ((Algebra.ofId R T.B).commutes b).symm
end GlobalTheory.Published.AbelianDeRham.Test
