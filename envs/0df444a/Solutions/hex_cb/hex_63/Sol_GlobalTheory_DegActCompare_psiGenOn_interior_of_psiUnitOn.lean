-- Prove2me | solution 1 for GlobalTheory.DegActCompare.psiGenOn_interior_of_psiUnitOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:18:00.974052+00:00
-- url     : https://prove2.me/submissions/80995cb9-4db4-4279-9d6f-ba19c10fe542

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusGraphMaps
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PsiUnitOnIffInterior
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Theorems.hex_1d.hex_b2.Thm_GlobalTheory_DegActCompare_generic_le
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
theorem _root_.solution {U : Set (Spec (CommRingCat.of R))} (h : PsiUnitOn D χ U) :
    TorusGraphMaps.PsiGenOn D χ (interior U) := by
  intro x hx
  obtain ⟨i, hi⟩ := exists_chart D.P.isLB ((D.c χ).left x)
  obtain ⟨V, hV, hxV, hle⟩ := exists_isAffineOpen_mem_and_subset (X := Spec (CommRingCat.of R)) (x := x)
    (U := ⟨interior U, isOpen_interior⟩ ⊓ (D.c χ).left ⁻¹ᵁ D.P.L.U i) ⟨hx, hi⟩
  have h₂ : V ≤ (D.c χ).left ⁻¹ᵁ D.P.L.U i := fun y hy => (hle hy).2
  obtain ⟨r, hr, e⟩ := h (fun _ => i) V hV (fun y hy => interior_subset (hle hy).1) h₂ (generic_le D χ _ h₂)
  exact ⟨fun _ => i, V, hxV, h₂, generic_le D χ _ h₂, hr.unit, Units.ext e⟩
end GlobalTheory.DegActCompare
