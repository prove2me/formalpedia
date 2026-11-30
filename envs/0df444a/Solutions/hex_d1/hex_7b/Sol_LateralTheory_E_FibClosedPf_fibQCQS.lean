-- Prove2me | solution 1 for LateralTheory.E.FibClosedPf.fibQCQS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:37.501857+00:00
-- url     : https://prove2.me/submissions/5cfb338f-f301-461c-a6b2-5d4ac5a92512

import Definitions.hex_5e.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_FibClosed
import Definitions.hex_55.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibClosedPf
import Theorems.hex_94.hex_40.Thm_LateralTheory_E_FibClosedPf_fm_isPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf
open LateralTheory LateralTheory.E LateralTheory.E.FibClosedPf
namespace LateralTheory.E.FibClosedPf
theorem _root_.solution : FibQCQS := by
  intro A _ _ Z S c p _ _
  exact ⟨MorphismProperty.of_isPullback (P := @QuasiCompact) (fm_isPullback c p).flip ‹_›,
    MorphismProperty.of_isPullback (P := @QuasiSeparated) (fm_isPullback c p).flip ‹_›⟩
end LateralTheory.E.FibClosedPf
