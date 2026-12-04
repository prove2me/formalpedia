-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.bumpQ_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:22:35.911245+00:00
-- url     : https://prove2.me/submissions/cf901cc8-cdd6-4ec6-bcf6-e4cccebf1749

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Theorems.hex_69.hex_a1.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_eq_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Metric Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution {r : ℝ} (hr : 0 < r) : HasCompactSupport (bumpQ (n := n) r) := by
  refine HasCompactSupport.intro (isCompact_closedBall (1 : Matrix (Fin n) (Fin n) ℂ) r) fun m hm => ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hm
  exact bumpQ_eq_zero hr hm.le
end Formalism.IndefR.Eqv.KerDiag
