-- Prove2me | solution 1 for PositivityTheory.RgFd.cK_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:02:54.772436+00:00
-- url     : https://prove2.me/submissions/d8309d12-a8fa-43b1-ab8b-b86fc7742634

import Definitions.hex_5e.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_ModelFunctionsMultiply
import Definitions.hex_f1.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CKContinuous
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_28.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_cont_op


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open PositivityTheory PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ}
namespace PositivityTheory.RgFd
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ) : Continuous (cK T) :=
  (continuous_const.inner ((CompactHaarProbability.cont_op T).clm_apply continuous_const)).norm
end PositivityTheory.RgFd
