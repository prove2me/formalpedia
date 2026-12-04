-- Prove2me | solution 1 for Formalism.IndefR.Eqv.KerDiag.bumpQ_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:20:18.797356+00:00
-- url     : https://prove2.me/submissions/5b2468cf-68db-4bf6-ba42-d5961239540f

import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Theorems.hex_69.hex_a1.Thm_Formalism_IndefR_Eqv_KerDiag_bumpQ_eq_zero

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
theorem _root_.solution {r : ℝ} (hr : 0 < r) {m : Matrix (Fin n) (Fin n) ℂ} (hm : bumpQ r m ≠ 0) : ‖m - 1‖ < r := by
  by_contra h
  push_neg at h
  exact hm (bumpQ_eq_zero hr h)
end Formalism.IndefR.Eqv.KerDiag
