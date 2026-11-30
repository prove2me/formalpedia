-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.isFractionRing_ringOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:38:54.734807+00:00
-- url     : https://prove2.me/submissions/3ace144e-b0ed-4781-8555-4f2a8e8cac83

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap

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
theorem _root_.solution {V : M.Z.Opens} (hV : IsAffineOpen V) (hne : (V : Set M.Z).Nonempty) :
    IsFractionRing (M.ringOn V) Ω := by
  refine IsFractionRing.of_field _ _ fun x => ?_
  obtain ⟨a, b, -, h⟩ := exists_eq_div hV hne x
  exact ⟨⟨_, (mem_ringOn_iff_exists hne).2 ⟨a, rfl⟩⟩, ⟨_, (mem_ringOn_iff_exists hne).2 ⟨b, rfl⟩⟩, h⟩
end GlobalTheory.ZH.RatModel
