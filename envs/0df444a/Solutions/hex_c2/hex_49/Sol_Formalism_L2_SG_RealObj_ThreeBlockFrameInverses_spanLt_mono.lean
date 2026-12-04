-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.spanLt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:12:02.71259+00:00
-- url     : https://prove2.me/submissions/9f94d24d-41b9-49b0-a843-6f78588a8fd6

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
variable {n r : ℕ}
namespace Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
theorem _root_.solution (e : Fin r → Fin n → ℂ) {a b : ℕ} (h : a ≤ b) : spanLt e a ≤ spanLt e b := Submodule.span_mono (fun _ ⟨b, hb, hy⟩ => ⟨b, lt_of_lt_of_le hb h, hy⟩)
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
