-- Prove2me | solution 1 for GlobalTheory.UnipotentLog.commute_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:41.9888+00:00
-- url     : https://prove2.me/submissions/41a6b4f7-ae82-4a21-882f-d50fbbe44d04

import Mathlib
import Definitions.hex_22.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommutingStatement
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeriesStatement
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZeroStatement
import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentPolynomialInLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipotentLog
namespace GlobalTheory.UnipotentLog
theorem _root_.solution {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ} (h : Commute X Y) :
    Commute (lg d X) (lg d Y) := by
  unfold lg
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact ((h.pow_pow _ _).smul_left _).smul_right _
end GlobalTheory.UnipotentLog
