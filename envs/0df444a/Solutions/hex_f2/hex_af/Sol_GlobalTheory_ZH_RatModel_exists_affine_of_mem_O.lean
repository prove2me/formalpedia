-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.exists_affine_of_mem_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:35:49.949985+00:00
-- url     : https://prove2.me/submissions/b77dad26-b234-4ff4-a043-14c9a13fcdc5

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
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
namespace GlobalTheory.ZH.RatModel
theorem _root_.solution {z : M.Z} {x : Ω} (hx : x ∈ M.O z) {V : M.Z.Opens} (hV : z ∈ V) :
    ∃ (U : M.Z.Opens) (f : Γ(M.Z, U)), IsAffineOpen U ∧ z ∈ U ∧ U ≤ V ∧ valF M.pt U f = x := by
  obtain ⟨W, g, hW, rfl⟩ := hx
  obtain ⟨U, hU, hzU, hUs⟩ := exists_isAffineOpen_mem_and_subset (U := W ⊓ V) (x := z) ⟨hW, hV⟩
  have hle : U ≤ W ⊓ V := fun a ha => hUs ha
  exact ⟨U, resG M.Z (hle.trans inf_le_left) g, hU, hzU, hle.trans inf_le_right, M.valF_resG _ ⟨z, hzU⟩ g⟩
end GlobalTheory.ZH.RatModel
