-- Prove2me | solution 1 for LateralTheory.E.LZHensFinitePf.hensIdemLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:01:27.130209+00:00
-- url     : https://prove2.me/submissions/2a8e06d9-3a1c-426a-b09b-dbb3c028b26a

import Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_fd.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LZHensFinitePf
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_exists_idempotent_lift_of_henselian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.LZHensFinitePf
namespace LateralTheory.E.LZHensFinitePf
theorem _root_.solution : HensIdemLift := by
  intro A _ _ _ B _ _ _ e he
  exact GlobalTheory.exists_idempotent_lift_of_henselian A (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective he
end LateralTheory.E.LZHensFinitePf
