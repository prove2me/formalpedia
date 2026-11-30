-- Prove2me | solution 1 for GlobalTheory.IwConst.nrm_cmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:31:12.706138+00:00
-- url     : https://prove2.me/submissions/879f1d40-6528-4a7d-be3a-d31a20cd4999

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_c0.hex_4b.Thm_GlobalTheory_IwConst_hs_cmb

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
theorem _root_.solution {E : Fin d → Matrix (Fin n) (Fin n) ℂ} (h : IsON E) (x : Fin d → ℝ) : nrm (cmb E x) = len x := by rw [nrm, hs_cmb h, len]
end GlobalTheory.IwConst
