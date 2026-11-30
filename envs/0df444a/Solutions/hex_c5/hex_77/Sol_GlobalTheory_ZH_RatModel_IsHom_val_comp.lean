-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsHom.val_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:35.993037+00:00
-- url     : https://prove2.me/submissions/48f66449-3201-4183-b32f-5cd954c363e6

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton
import Theorems.hex_56.hex_97.Thm_GlobalTheory_ZH_RatModel_IsHom_valF_app
import Theorems.hex_84.hex_68.Thm_GlobalTheory_Points_valF_eq_valR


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
variable {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'} {f : M'.Z ⟶ M.Z}
namespace GlobalTheory.ZH.RatModel
namespace IsHom
theorem _root_.solution (hf : M.IsHom M' φ f) {K : Type} [Field K] (y : Sp K ⟶ M'.Z) (w : Sp K) {x : Ω}
    (hx : x ∈ M.O (f (y w))) : M.val (y ≫ f) x = M'.val y (φ x) := by
  obtain ⟨U, a, hz, rfl⟩ := mem_O.1 hx
  have hy : Set.range y ⊆ (f ⁻¹ᵁ U : Set M'.Z) := by
    rw [range_eq_singleton y w]
    exact Set.singleton_subset_iff.2 hz
  have hyf : Set.range (y ≫ f) ⊆ (U : Set M.Z) := by
    rw [range_eq_singleton (y ≫ f) w]
    exact Set.singleton_subset_iff.2 hz
  rw [val_valF hyf, val_eq hy (hf.valF_app ⟨f (y w), hz⟩ a), valF_eq_valR, valF_eq_valR]
  exact valR_comp y f U a
end IsHom
end GlobalTheory.ZH.RatModel
