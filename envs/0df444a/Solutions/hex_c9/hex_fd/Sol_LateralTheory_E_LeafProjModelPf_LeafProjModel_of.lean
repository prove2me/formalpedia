-- Prove2me | solution 1 for LateralTheory.E.LeafProjModelPf.LeafProjModel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:04:24.830135+00:00
-- url     : https://prove2.me/submissions/144f26a8-d7c7-4aef-b526-2f9ee62c5e10

import Definitions.hex_21.hex_8e.Def_Development_EtaleCohomology_EtaleSheaves_LeafCloseBCut
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b3.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjModelPf
import Theorems.hex_3d.hex_48.Thm_LateralTheory_E_LeafProjModelPf_leafImageIntegral
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjModelPf
namespace LateralTheory.E.LeafProjModelPf
theorem _root_.solution (h1 : LeafQProjImm) : LateralTheory.E.LeafCloseBCut.LeafProjModel := by
  intro k _ A _ _ _ _
  obtain ⟨N, φ, hi, hq, hc⟩ := h1 k A
  refine ⟨φ.image, φ.imageι ≫ ReciprocityTheory.ChartRestriction.G.Geo.Tor.PSpace.str k N, φ.toImage, leafImageIntegral φ inferInstance,
    ?_, inferInstance, ?_⟩
  · have := ReciprocityTheory.ChartRestriction.G.Geo.Tor.isProper_str k N
    infer_instance
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι]; exact hc
end LateralTheory.E.LeafProjModelPf
