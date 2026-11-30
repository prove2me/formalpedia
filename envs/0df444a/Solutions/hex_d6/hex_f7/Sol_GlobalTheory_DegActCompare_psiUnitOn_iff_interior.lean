-- Prove2me | solution 1 for GlobalTheory.DegActCompare.psiUnitOn_iff_interior
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:52:05.023818+00:00
-- url     : https://prove2.me/submissions/8c54143c-77c3-4bde-81cf-5e7e37a09bc4

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusGraphMaps
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PsiUnitOnIffInterior
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Theorems.hex_cb.hex_63.Thm_GlobalTheory_DegActCompare_psiGenOn_interior_of_psiUnitOn
import Theorems.hex_35.hex_13.Thm_GlobalTheory_DegActCompare_psiUnitOn_of_psiGenOn
import Theorems.hex_8f.hex_c6.Thm_GlobalTheory_DegActCheck_psiUnitOn_iff_interior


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DegActCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R]
variable (D : DegPre R) (χ : D.X)
namespace GlobalTheory.DegActCompare
theorem _root_.solution (U : Set (Spec (CommRingCat.of R))) :
    PsiUnitOn D χ U ↔ TorusGraphMaps.PsiGenOn D χ (interior U) :=
  ⟨psiGenOn_interior_of_psiUnitOn D χ,
    fun h => (DegActCheck.psiUnitOn_iff_interior D χ U).2 (psiUnitOn_of_psiGenOn D χ h)⟩
end GlobalTheory.DegActCompare
