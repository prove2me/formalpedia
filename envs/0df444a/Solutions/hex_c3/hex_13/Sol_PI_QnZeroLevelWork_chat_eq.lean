-- Prove2me | solution 1 for PI.QnZeroLevelWork.chat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:21:49.091652+00:00
-- url     : https://prove2.me/submissions/46830ac3-e385-438e-b0c4-bd43efabba42

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_c8.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZeroLevelIndex_SecondMinorZeroLevelFormula
import Theorems.hex_14.hex_65.Thm_P2M_PI_QnZeroLevelWork_chat_eq__a258e55e8e4b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.QnZeroLevelWork
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ}
namespace PI.QnZeroLevelWork
theorem _root_.solution (u : ℂ) (a β : Mx (k + 1) r → Fin (mdim (k + 1) r 0) → ℂ) (f : Mx (k + 1) r → E) :
    chatL (EH (k + 1) r) (posL (k + 1) r 0) u a β f =
      chatOp (m := 2 * r + k + 1) (EabH (Hpk (k + 1) r)) u a β f :=
  chat_eq' u a β f
end PI.QnZeroLevelWork
