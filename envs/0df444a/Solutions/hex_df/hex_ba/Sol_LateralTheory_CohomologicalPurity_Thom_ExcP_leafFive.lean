-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.leafFive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:50:56.780426+00:00
-- url     : https://prove2.me/submissions/56c85d22-3b62-4ca4-b15c-569a1c28dc3c

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_7b.hex_a3.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcPPf
import Theorems.hex_58.hex_b3.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_five

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP
namespace LateralTheory.CohomologicalPurity.Thom.ExcP
theorem _root_.solution : LeafFive := by
  intro δ hδ q P' P φ h' h hl hr n i
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  exact five δ hδ q φ h' h hl hr m i
end LateralTheory.CohomologicalPurity.Thom.ExcP
