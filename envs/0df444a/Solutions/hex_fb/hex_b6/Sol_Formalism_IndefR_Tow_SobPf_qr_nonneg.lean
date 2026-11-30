-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.qr_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:33:41.410656+00:00
-- url     : https://prove2.me/submissions/8602f829-aefe-414c-89cd-aed9c4e5bafd

import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_7a.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix MeasureTheory Topology Filter
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ}
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution (k : Fin n → Fin n → ℂ) : 0 ≤ qr k := by
  unfold qr
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => sq_nonneg _
end Formalism.IndefR.Tow.SobPf
