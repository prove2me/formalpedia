-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.norm_val_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:17:38.512411+00:00
-- url     : https://prove2.me/submissions/a0a50139-76a3-4051-9c92-bc9fef9e510b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Theorems.hex_06.hex_f8.Thm_GlobalTheory_ZH_mem_OO_iff
import Theorems.hex_fc.hex_93.Thm_GlobalTheory_ZH_RatModel_val_gPt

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
variable (M)
variable {M}
variable {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ M.Z} {z : M.Z}
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution (h : y (cPt p) = z) {x : Ω} (hx : x ∈ M.O z) : ‖M.val (gPt p ≫ y) x‖ ≤ 1 := by
  have e : M.val (gPt p ≫ y) x = (valLoc y z (h ▸ specializes_rfl) ⟨x, hx⟩ : OO p) := val_gPt h ⟨x, hx⟩
  rw [e]
  exact (mem_OO_iff _).1 (SetLike.coe_mem _)
end GlobalTheory.ZH.RatModel
