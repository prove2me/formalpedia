-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.exists_isGreatest_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:56:06.127045+00:00
-- url     : https://prove2.me/submissions/7c638e84-4e69-4e58-8e6e-d246b4e74df4

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Theorems.hex_15.hex_e7.Thm_NRR_Geometry_ConvexBody_exists_isMaxOn_inner

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (u : E) :
    ∃ x ∈ (K : Set E),
      IsGreatest ((fun x : E => (inner ℝ x u : ℝ)) '' (K : Set E)) (inner ℝ x u) := by
  obtain ⟨x, hx, hmax⟩ := K.exists_isMaxOn_inner u
  refine ⟨x, hx, ⟨⟨x, hx, rfl⟩, ?_⟩⟩
  rintro b ⟨y, hy, rfl⟩
  exact hmax hy
end NRR.Geometry.ConvexBody
