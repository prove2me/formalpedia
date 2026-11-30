-- Prove2me | solution 1 for ModelDimension.Alg.infinite_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:46:03.099508+00:00
-- url     : https://prove2.me/submissions/ac2f2ea4-4fd5-41ac-aded-917c5a3dad4a

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
variable {K : Type} [NormedField K]
namespace ModelDimension.Alg
theorem _root_.solution {π : K} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {D : Set K} (hD : Dense D) (x : K) (r : ℝ)
    (hr : 0 < r) : (D ∩ Metric.ball x r).Infinite := by
  letI : NontriviallyNormedField K := NontriviallyNormedField.ofNormNeOne ⟨π, h0, h1.ne⟩
  intro hfin
  have hU : IsOpen (Metric.ball x r \ (D ∩ Metric.ball x r)) :=
    Metric.isOpen_ball.sdiff hfin.isClosed
  have hne : (Metric.ball x r \ (D ∩ Metric.ball x r)).Nonempty :=
    ((infinite_of_mem_nhds x (Metric.ball_mem_nhds x hr)).diff hfin).nonempty
  obtain ⟨y, hyU, hyD⟩ := hD.inter_open_nonempty _ hU hne
  exact hyU.2 ⟨hyD, hyU.1⟩
end ModelDimension.Alg
