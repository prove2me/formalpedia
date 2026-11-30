-- Prove2me | solution 1 for GlobalTheory.PadicLogUnits.continuousOn_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:43:28.382161+00:00
-- url     : https://prove2.me/submissions/4dcb15ce-6ab0-4f7f-95c4-9cdb34023f1b

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Theorems.hex_72.hex_c5.Thm_GlobalTheory_PadicLogUnits_norm_term_le
import Theorems.hex_ec.hex_70.Thm_GlobalTheory_PadicLogUnits_summable_geo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.PadicLogUnits
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.PadicLogUnits
theorem _root_.solution : ContinuousOn (lg (l := l)) {x | ‖x - 1‖ ≤ 1 / 3} := by
  refine continuousOn_tsum (fun k => ?_) (summable_geo (1 / 3)) (fun k x hx => ?_)
  · unfold term
    fun_prop
  · refine (norm_term_le hx k).trans ?_
    gcongr
    exact hx
end GlobalTheory.PadicLogUnits
