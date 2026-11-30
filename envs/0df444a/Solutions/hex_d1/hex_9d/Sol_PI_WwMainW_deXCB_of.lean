-- Prove2me | solution 1 for PI.WwMainW.deXCB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:23:05.404094+00:00
-- url     : https://prove2.me/submissions/3e6ea4cb-a969-4630-84b4-3078a96845dc

import Mathlib
import Definitions.hex_f3.hex_7c.Def_Formalism_PeriodIntegrals_WwMain
import Definitions.hex_5e.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LFunctionMinors_FintypeColChoice
import Definitions.hex_8d.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LFunctionMinors_DeXCBOf
import Theorems.hex_1d.hex_76.Thm_PI_WwMainW_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset Matrix
noncomputable section
open PI PI.WwMainW
open PI.WwMain PI.WwMain.KM
namespace PI.WwMainW
theorem _root_.solution (hCB : CBSorted) : DeXCB := by
  unfold DeXCB
  intro Lt _ _ l _ N0 N1 nu z y'
  unfold DeX minY Gxz
  simp only [block hCB l N0 N1 z y', map_prod, ← Finset.prod_mul_distrib]
  simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
  first
    | rfl
    | (congr 1)
    | exact Finset.sum_congr (Subsingleton.elim _ _) fun _ _ => rfl
end PI.WwMainW
