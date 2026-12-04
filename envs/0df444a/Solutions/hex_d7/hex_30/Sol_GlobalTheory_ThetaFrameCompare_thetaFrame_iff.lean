-- Prove2me | solution 1 for GlobalTheory.ThetaFrameCompare.thetaFrame_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:22:01.731481+00:00
-- url     : https://prove2.me/submissions/7f444a97-fd80-4921-8aa3-36d93f621392

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_d8.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfS
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_02.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaFramePullback
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Theorems.hex_59.hex_ab.Thm_GlobalTheory_ThetaFrameCompare_frame_iff
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_ThetaFrameCompare_exists_coeffMap
import Theorems.hex_1f.hex_4d.Thm_GlobalTheory_ThetaFrameCompare_thetaFrameAll_of_thetaFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ThetaFrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.ThetaFramePullback
namespace GlobalTheory.ThetaFrameCompare
theorem _root_.solution (hG : GenFibreAll) : ThetaFrame ↔ ThetaFrameAll ∧ FibreGenerator := by
  refine ⟨fun h => ⟨thetaFrameAll_of_thetaFrame h, ?_⟩, fun ⟨h, h₀⟩ => ?_⟩
  · rintro E _ _ _ H Dw l Xo c O _ β Y hP T ξ z x ⟨hz, rfl⟩ G mG
    obtain ⟨io, hio⟩ := exists_coeffMap z
    obtain ⟨t', m₁, m₂, -⟩ := hG E H Dw l Xo c T io O β Y ξ z hz hio G mG
    exact ((frame_iff m₁ m₂).1 (h E H Dw l Xo c O β Y hP T ξ z _ ⟨hz, rfl⟩ G mG)).2
  · rintro E _ _ _ H Dw l Xo c O _ β Y hP T ξ z x ⟨hz, rfl⟩ G mG
    obtain ⟨io, hio⟩ := exists_coeffMap z
    obtain ⟨t', m₁, m₂, -⟩ := hG E H Dw l Xo c T io O β Y ξ z hz hio G mG
    exact (frame_iff m₁ m₂).2 ⟨h E H Dw l Xo c T io O β Y hP ξ z hz hio G mG,
      h₀ E H Dw l Xo c O β Y hP T ξ z _ ⟨hz, rfl⟩ G mG⟩
end GlobalTheory.ThetaFrameCompare
