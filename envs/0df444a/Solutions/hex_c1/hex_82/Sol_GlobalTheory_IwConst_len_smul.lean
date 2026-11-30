-- Prove2me | solution 1 for GlobalTheory.IwConst.len_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:24:47.594788+00:00
-- url     : https://prove2.me/submissions/60f14c50-535f-4420-b120-567e636c7bb9

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_7e.hex_d5.Thm_GlobalTheory_IwConst_len_eq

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
namespace GlobalTheory.IwConst
theorem _root_.solution (c : ℝ) (x : Fin d → ℝ) : len (c • x) = |c| * len x := by rw [len_eq, len_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
end GlobalTheory.IwConst
