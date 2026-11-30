-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_hess.J.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:17:54.037913+00:00
-- url     : https://prove2.me/submissions/d2c96577-78e8-44da-bf70-36beadf3e68f

import Mathlib
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace PositivityTheory.Xgp.fib_hess
namespace J
theorem _root_.solution {f : E → ℝ} {z : E} {v v' : ℝ} {L L' : E → ℝ} {B B' : E → E → ℝ}
    (h : J f z v L B) (hv : v = v') (hL : ∀ u, L u = L' u) (hB : ∀ u w, B u w = B' u w) :
    J f z v' L' B' :=
  ⟨h.cd, h.val.trans hv, fun u => (h.d1 u).trans (hL u), fun u w => (h.d2 u w).trans (hB u w)⟩
end J
end PositivityTheory.Xgp.fib_hess
