-- Prove2me | solution 1 for GlobalTheory.NilpExpLog.X_dvd_logPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:04:42.6179+00:00
-- url     : https://prove2.me/submissions/62b71d34-5af0-461c-9445-b8c71189a6c2

import Mathlib
import Definitions.hex_77.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset
open GlobalTheory GlobalTheory.NilpExpLog
namespace GlobalTheory.NilpExpLog
theorem _root_.solution (D : ℕ) : (X : ℚ[X]) ∣ logPoly D :=
  dvd_sum fun j _ => dvd_mul_of_dvd_right (dvd_pow_self X (Nat.succ_ne_zero j)) _
end GlobalTheory.NilpExpLog
