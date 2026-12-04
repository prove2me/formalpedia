-- Prove2me | solution 2 for GlobalTheory.T.exists_section_primitiveBundle_translate_localRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:22:26.579692+00:00
-- url     : https://prove2.me/submissions/7adf757b-8a5a-4023-8378-c059c5369677

import Mathlib
import Definitions.hex_63.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionPrimitiveBundleTranslateLocalRing
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_97.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionPrimitiveBundleTranslateLocalRingStatement
import Theorems.hex_e0.hex_46.Thm_GlobalTheory_PrimitiveOverLocalRing_exists_section_translate
import Theorems.hex_c3.hex_0a.Thm_GlobalTheory_PrimitiveOverValuationRing_exists_section_translate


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Laws → Laws2 → ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (P : PolAV (Spec (CommRingCat.of A))) (O : LB P.A.left), O.IsLB → (∃ u : LB.Gen (abelian₂ P.A O), u.IsGen) → ∃ x : 𝟙_ _ ⟶ P.A, LBIso O (LB.LinComb P.L (K := Fin 2) ![((toUnit P.A ≫ x) * 𝟙 P.A).left, 𝟙 P.A.left] ![1, -1]) := by
  first | exact @GlobalTheory.PrimitiveOverLocalRing.exists_section_translate | exact GlobalTheory.PrimitiveOverLocalRing.exists_section_translate | (intros; apply GlobalTheory.PrimitiveOverLocalRing.exists_section_translate <;> assumption)
end _root_.GlobalTheory.T
