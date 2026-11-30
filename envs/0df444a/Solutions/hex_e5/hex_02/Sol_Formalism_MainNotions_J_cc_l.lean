-- Prove2me | solution 1 for Formalism.MainNotions.J.cc_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T10:05:22.919057+00:00
-- url     : https://prove2.me/submissions/d8d3ee01-f29e-423f-a0dd-c8760897ddb5

import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {p : ℕ} [Fact p.Prime] (g : G1 p) {σ τ : Type}
namespace Formalism.MainNotions.J
theorem _root_.solution : PowerSeries.constantCoeff g.l = 0 := by
  unfold G1.l
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Formalism.MainNotions.TaylorLogMetric.flog, PowerSeries.coeff_mk, if_pos rfl]
end Formalism.MainNotions.J
