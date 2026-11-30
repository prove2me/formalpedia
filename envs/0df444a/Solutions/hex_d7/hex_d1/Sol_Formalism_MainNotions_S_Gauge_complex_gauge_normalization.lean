-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.complex_gauge_normalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:14:19.298348+00:00
-- url     : https://prove2.me/submissions/dd2b9bea-50e2-4c1a-8603-d564bf2c4f6e

import Definitions.hex_42.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfM
import Definitions.hex_3e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfVF
import Definitions.hex_83.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPf
import Theorems.hex_9b.hex_ab.Thm_Formalism_MainNotions_S_Gauge_cdGauge_of_lamVol
import Theorems.hex_13.hex_56.Thm_Formalism_MainNotions_S_Gauge_lamVol_of_sum_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hcd : Formalism.BasicNotions.cdScaleTie D) (n : ℕ) (ε : Fin n → Bool) : CdGauge D n ε :=
  cdGauge_of_lamVol D hcd (fun ε e => lamVol_of_sum_equiv ε e) n ε
end Formalism.MainNotions.S.Gauge
