-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dpb_sylv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:18:06.342318+00:00
-- url     : https://prove2.me/submissions/3fdd0b8a-dcba-4eeb-8e99-090a53b773ae

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_cf.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (f : W →ₗ[ℝ] V) (g : V →ₗ[ℝ] W) :
    LinearMap.det (1 + f ∘ₗ g : V →ₗ[ℝ] V) = LinearMap.det (1 + g ∘ₗ f : W →ₗ[ℝ] W) := by
  classical
  let bV := Module.finBasis ℝ V
  let bW := Module.finBasis ℝ W
  rw [← LinearMap.det_toMatrix bV, ← LinearMap.det_toMatrix bW, map_add, map_add,
    LinearMap.toMatrix_comp bV bW bV, LinearMap.toMatrix_comp bW bV bW, LinearMap.toMatrix_one,
    LinearMap.toMatrix_one]
  exact Matrix.det_one_add_mul_comm _ _
end ReciprocityTheory.ChartRestriction.DS
