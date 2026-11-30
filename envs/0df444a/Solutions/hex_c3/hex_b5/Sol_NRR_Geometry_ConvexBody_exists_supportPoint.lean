-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.exists_supportPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:04:52.435287+00:00
-- url     : https://prove2.me/submissions/444a792c-b8f9-44d5-84ab-98779286db40

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Theorems.hex_fa.hex_9c.Thm_NRR_Geometry_ConvexBody_exists_isGreatest_image

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (u : E) :
    ∃ x ∈ (K : Set E), (inner ℝ x u : ℝ) = supportFunction K u := by
  obtain ⟨x, hx, hgr⟩ := K.exists_isGreatest_image u
  exact ⟨x, hx, (hgr.csSup_eq).symm⟩
end NRR.Geometry.ConvexBody
