-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.ruleIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:10:03.358401+00:00
-- url     : https://prove2.me/submissions/3764045e-d0e5-4a0c-b75d-4b2a55fb26c2

import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Definitions.hex_da.hex_13.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIrr
import Theorems.hex_f6.hex_4f.Thm_Formalism_MainNotions_V_Pf_V2_Calc_GMod_IsGr_eventually_gr_le
import Theorems.hex_a6.hex_ec.Thm_Formalism_MainNotions_V_Pf_V2_Calc_HidaSetting_iSup_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution : RuleIrr := by
  rintro k X F hF ⟨N, hN⟩
  filter_upwards [hF.eventually_gr_le X.std X.iSup_eq_top N] with m hm
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  refine Submodule.smul_induction_on (hm y hy) ?_ ?_
  · intro a ha z _
    exact Module.mem_annihilator.1 (hN ha) z
  · intro x y hx hy
    rw [hx, hy, add_zero]
end Formalism.MainNotions.V.Pf.V2.Calc
