-- Prove2me | solution 1 for GlobalTheory.IwConst.nrm_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:08:55.042503+00:00
-- url     : https://prove2.me/submissions/b87df819-69b5-41f4-9cc3-a5b2ef7111c0

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_IwConst_nrm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}
open scoped Matrix.Norms.Frobenius
namespace GlobalTheory.IwConst
theorem _root_.solution (X Y : Matrix (Fin n) (Fin n) ℂ) : nrm (X * Y) ≤ nrm X * nrm Y := by
  rw [nrm_eq, nrm_eq, nrm_eq]
  exact Matrix.frobenius_norm_mul X Y
end GlobalTheory.IwConst
