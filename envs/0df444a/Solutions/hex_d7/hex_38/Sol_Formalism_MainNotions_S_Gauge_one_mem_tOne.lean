-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.one_mem_tOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:03:49.441714+00:00
-- url     : https://prove2.me/submissions/913a4297-bc4a-49d5-a610-44cfad15ac08

import Definitions.hex_1e.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Theorems.hex_60.hex_0d.Thm_Formalism_MainNotions_S_Gauge_zero_mem_sOne
import Theorems.hex_60.hex_37.Thm_Formalism_MainNotions_S_Gauge_exp_mem_tOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) : (1 : MxC n) ∈ tOne ε := by
  have := exp_mem_tOne (zero_mem_sOne ε); rwa [NormedSpace.exp_zero] at this
end Formalism.MainNotions.S.Gauge
