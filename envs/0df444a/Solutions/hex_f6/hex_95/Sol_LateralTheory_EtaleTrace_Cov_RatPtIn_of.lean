-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.RatPtIn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:39:15.347138+00:00
-- url     : https://prove2.me/submissions/0609342d-af06-4ca6-a303-b924b5c00088

import Definitions.hex_4e.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_FibrePf
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Definitions.hex_4c.hex_85.Def_Development_EtaleCohomology_EtaleTrace_RatPtInPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution : RatPtIn := by
  intro k _ _ P r hr V hV
  have := hr
  have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨x, hxV, hxc⟩ := nonempty_inter_closedPoints hV V.isOpen.isLocallyClosed
  refine ⟨⟨pointOfClosedPoint r x hxc, pointOfClosedPoint_comp r x hxc⟩, fun a => ?_⟩
  have h := pointOfClosedPoint_apply r x hxc a
  show (pointOfClosedPoint r x hxc) a ∈ V
  rw [h]; exact hxV
end LateralTheory.EtaleTrace.Cov
