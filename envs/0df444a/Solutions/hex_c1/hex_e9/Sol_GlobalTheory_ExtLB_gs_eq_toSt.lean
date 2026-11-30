-- Prove2me | solution 1 for GlobalTheory.ExtLB.gs_eq_toSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:03:57.004834+00:00
-- url     : https://prove2.me/submissions/42b9cb37-c1f0-4388-b7db-723971389239

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_74.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormal
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ExtLB
open IsLocalRing
variable {X : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
namespace GlobalTheory.ExtLB
theorem _root_.solution (f : Sp A ⟶ X) (U : X.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) (y : Sp A) (a : Γ(X, U)) :
    gs f y U a = toSt y (ev f U h a) := by
  rw [gs_eq f y U (h (Set.mem_univ y))]
  change _ = ((f.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of A)).hom) ≫ (Scheme.ΓSpecIso (.of A)).inv ≫
    (Sp A).presheaf.germ ⊤ y trivial).hom a
  rw [Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.appLE, Category.assoc]
  exact (TopCat.Presheaf.germ_res_apply (Sp A).presheaf (homOfLE h) y (Set.mem_univ y) _).symm
end GlobalTheory.ExtLB
