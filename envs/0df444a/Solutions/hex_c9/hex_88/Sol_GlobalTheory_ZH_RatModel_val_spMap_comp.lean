-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.val_spMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:00:22.181486+00:00
-- url     : https://prove2.me/submissions/50470952-835a-4b57-b5f4-0cd37592d937

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Theorems.hex_84.hex_68.Thm_GlobalTheory_Points_valF_eq_valR
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points
attribute [instance] RatModel.integral
open GlobalTheory.ZH.RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
variable {M}
variable (M)
variable {M}
variable (M)
variable {M}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {C K : Type} [CommRing C] [IsLocalRing C] [Field K] (σ : C →+* K) (y : Sp C ⟶ M.Z)
    {z : M.Z} (h : y (IsLocalRing.closedPoint C) ⤳ z) (x : M.O z) :
    M.val (spMap σ ≫ y) x = σ (valLoc y z h x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨U, f, hz, rfl⟩ := mem_O.1 hx
  have hy : ⊤ ≤ y ⁻¹ᵁ U := (le_preimage_iff y U).2 (h.mem_open U.isOpen hz)
  have hy' : ⊤ ≤ (spMap σ ≫ y) ⁻¹ᵁ U := le_preimage_comp (spMap σ) y hy (le_preimage_top _)
  refine Eq.trans ?_ (congrArg σ (valLoc_valF y h hz f)).symm
  show M.val (spMap σ ≫ y) (valF M.pt U f) = _
  rw [val_valF ((top_le_preimage_iff _ U).1 hy'), valF_eq_valR, valR_spMap_comp σ y U hy f]
end GlobalTheory.ZH.RatModel
