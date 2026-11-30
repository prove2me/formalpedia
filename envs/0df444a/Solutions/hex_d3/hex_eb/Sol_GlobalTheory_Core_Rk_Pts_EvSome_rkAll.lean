-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.EvSome.rkAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:59:18.044673+00:00
-- url     : https://prove2.me/submissions/b0e44cb4-44ac-4e26-90b8-94aa7814a654

import Mathlib
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_UnfoldingConstantsPos
import Definitions.hex_6c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerInclOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace
variable (D : D7) (u : D.what₂.Word)
open GlobalTheory.Core.Rk.Pts
variable (F : Pts)
namespace GlobalTheory.Core.Rk.Pts
namespace EvSome
theorem _root_.solution {F : Pts} (h : F.EvSome fun _ D u => RK D u) : F.RKAll := h
end EvSome
end GlobalTheory.Core.Rk.Pts
