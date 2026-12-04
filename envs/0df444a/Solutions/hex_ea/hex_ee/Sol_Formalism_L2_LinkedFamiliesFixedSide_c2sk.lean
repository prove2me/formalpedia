-- Prove2me | solution 1 for Formalism.L2.LinkedFamiliesFixedSide.c2sk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:04:17.009577+00:00
-- url     : https://prove2.me/submissions/7bf72b99-2198-4320-8117-4cf7c0f8b80c

import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_6e.hex_cf.Def_Formalism_LocalToGlobal_ClassSR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2
namespace Formalism.L2
namespace LinkedFamiliesFixedSide
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : LinkedFamiliesFixedSide Fm) : LinkedFamiliesKernelFrame Fm := by
  obtain ⟨x0, h⟩ := h
  exact ⟨x0, fun x hx hx0 i => let ⟨T, _, _⟩ := h x hx hx0 i; ⟨T⟩⟩
end LinkedFamiliesFixedSide
end Formalism.L2
