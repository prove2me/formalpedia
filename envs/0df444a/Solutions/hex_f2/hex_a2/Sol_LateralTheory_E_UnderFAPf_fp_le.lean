-- Prove2me | solution 1 for LateralTheory.E.UnderFAPf.fp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:56.747856+00:00
-- url     : https://prove2.me/submissions/c089e760-cdd1-40e5-89c6-e27b4fce1bb0

import Definitions.hex_f0.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_IECompPf
import Definitions.hex_4a.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_UnderFAOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Cardinal
open LateralTheory LateralTheory.E LateralTheory.E.UnderFAPf
attribute [local instance] fact_isRegular_aleph0
namespace LateralTheory.E.UnderFAPf
theorem _root_.solution (X : CommRingCat.{0}) : FP X ≤ isCardinalPresentable (Under X) (ℵ₀ : Cardinal.{0}) := by
  intro S hS
  have h := CommRingCat.isFinitelyPresentable_under X S hS
  exact h
end LateralTheory.E.UnderFAPf
