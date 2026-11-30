-- Prove2me | solution 1 for GlobalTheory.UnipotentLog.continuous_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:43.950801+00:00
-- url     : https://prove2.me/submissions/ddff9d81-b317-4fc8-b6f6-a6f8ae684097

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
theorem _root_.solution (d : ℕ) : Continuous (lg d) := by
  unfold lg
  refine continuous_finset_sum _ fun j _ => ?_
  exact (continuous_pow (M := Matrix (Fin d) (Fin d) ℂ) (j + 1)).const_smul
    ((-1 : ℚ) ^ j / ((j : ℚ) + 1))
end GlobalTheory.UnipotentLog
