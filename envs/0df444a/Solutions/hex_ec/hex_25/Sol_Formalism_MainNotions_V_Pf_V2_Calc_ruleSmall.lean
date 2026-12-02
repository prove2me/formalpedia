-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.ruleSmall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T17:25:30.944177+00:00
-- url     : https://prove2.me/submissions/04acb50f-f34b-487d-ae25-282f8aec160a

import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Definitions.hex_d6.hex_af.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIso
import Definitions.hex_1a.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleShift
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection
import Definitions.hex_cf.hex_b5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_SumPowersetFinSucc
import Definitions.hex_17.hex_2f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleSmall
import Theorems.hex_66.hex_58.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Sm_hdiff_nil
import Theorems.hex_51.hex_fa.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Sm_hdiff_cons
import Theorems.hex_15.hex_72.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Sm_ev_shift
import Theorems.hex_fe.hex_c6.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Sm_step
import Theorems.hex_4c.hex_61.Thm_Formalism_MainNotions_V_Pf_V2_Calc_euler_additivity_of_rules
import Theorems.hex_be.hex_a3.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleFin
import Theorems.hex_61.hex_5d.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleGr
import Theorems.hex_01.hex_18.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ruleIso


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
open IsLocalRing Filter Finset
open Sm
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution : RuleSmall := by
  intro k X ts
  induction ts with
  | nil =>
    intro F _ _ _
    refine Eventually.of_forall fun m => ?_
    exact (hdiff_nil F m).symm
  | cons p ts ih =>
    obtain ⟨d, s⟩ := p
    intro F hV hF hA
    have hs : s ∈ X.𝒜 d := (hV (d, s) List.mem_cons_self).2
    have hV' : Valid X.𝒜 ts := fun p hp => hV p (List.mem_cons_of_mem _ hp)
    have h0 : ∀ᶠ m in atTop, chi ts F m = hdiff ts F m := ih F hV' hF hA
    filter_upwards [step (euler_additivity_of_rules ruleGr ruleFin ruleIso) ruleGr X ts F d s hV' hs hF hA, h0,
      ev_shift d h0] with m h1 h2 h3
    rw [h1, h2, h3]
    exact (hdiff_cons d s ts F m).symm
end Formalism.MainNotions.V.Pf.V2.Calc
