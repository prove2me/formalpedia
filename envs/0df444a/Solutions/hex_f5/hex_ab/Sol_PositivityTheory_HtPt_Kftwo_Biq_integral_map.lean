-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.integral_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:17:45.569244+00:00
-- url     : https://prove2.me/submissions/39b651b3-1c49-4d9d-8653-30021b780db9

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)
omit [CharZero F]
namespace PositivityTheory.HtPt.Kftwo.Biq
theorem _root_.solution {x : F} (f : F →+* F) (h : IsIntegral ℤ x) : IsIntegral ℤ (f x) := h.map f.toIntAlgHom
end PositivityTheory.HtPt.Kftwo.Biq
