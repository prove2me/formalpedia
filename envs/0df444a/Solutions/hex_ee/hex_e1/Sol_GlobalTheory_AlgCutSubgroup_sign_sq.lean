-- Prove2me | solution 1 for GlobalTheory.AlgCutSubgroup.sign_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:31:52.530608+00:00
-- url     : https://prove2.me/submissions/3e5dbf78-d7c5-465f-9bbd-5e0516624f89

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalPointsCountableDiscreteSubgroupAdelic
import Definitions.hex_3f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralPointsAlgebraSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.AlgCutSubgroup
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.AlgCutSubgroup
theorem _root_.solution : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by
  unfold Formalism.REAL.Jm
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num
end GlobalTheory.AlgCutSubgroup
