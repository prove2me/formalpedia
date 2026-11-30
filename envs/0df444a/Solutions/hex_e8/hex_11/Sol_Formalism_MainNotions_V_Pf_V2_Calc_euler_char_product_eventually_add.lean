-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.euler_char_product_eventually_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:31:31.858291+00:00
-- url     : https://prove2.me/submissions/53f55f78-b2d7-468f-833f-d5408d6dcc96

import Definitions.hex_fb.hex_c6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityDegreeZero
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Definitions.hex_d6.hex_af.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleIso
import Definitions.hex_1a.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleShift
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection
import Definitions.hex_ff.hex_0d.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerRuleProductZero
import Theorems.hex_f2.hex_17.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_IsGrHom_range_hom
import Theorems.hex_e3.hex_31.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_admissible_tail_of_cons_mem_ideal
import Theorems.hex_6f.hex_02.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_ann_le_quo
import Theorems.hex_42.hex_d1.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_ann_le_sub
import Theorems.hex_39.hex_70.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_ker3
import Theorems.hex_f1.hex_47.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_ker4
import Theorems.hex_f9.hex_12.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_kernel_inclusion_grading_comap
import Theorems.hex_8e.hex_d9.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_kernel_inclusion_product_exact
import Theorems.hex_ed.hex_56.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_kernel_inclusion_product_injective
import Theorems.hex_2b.hex_07.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_kernel_to_shift_quotient_isGraded
import Theorems.hex_ec.hex_16.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_mul_mem_annihilator_kernel
import Theorems.hex_34.hex_92.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_mul_mem_annihilator_product_kernel
import Theorems.hex_6e.hex_7c.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_mul_mem_annihilator_product_quotient
import Theorems.hex_74.hex_10.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_mul_mem_annihilator_shift_quotient
import Theorems.hex_7c.hex_31.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_product_kernel_to_kernel_isGraded
import Theorems.hex_37.hex_a1.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E7_quotient_to_product_quotient_isGraded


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
open E7
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (hE1 : EulerAdditivityExactSequence) (hGr : RuleGr) {k : ℕ} (X : HidaSetting k)
    (ts : List (Deg k × X.R)) (F : X.Mod) (d d' : Deg k) (s s' : X.R)
    (hV : Valid X.𝒜 ((d, s) :: (d', s') :: ts)) (hF : F.IsGr X.𝒜)
    (hA : admitted X.𝒜 ((d + d', s * s') :: ts) F.Ann) :
    ∀ᶠ m in atTop, chi ((d + d', s * s') :: ts) F m =
      chi ((d, s) :: ts) F m + chi ((d', s') :: ts) (F.shift d) m := by
  have hs : 0 ≤ d ∧ s ∈ X.𝒜 d := hV (d, s) List.mem_cons_self
  have hs' : 0 ≤ d' ∧ s' ∈ X.𝒜 d' := hV (d', s') (List.mem_cons_of_mem _ List.mem_cons_self)
  have hVt : Valid X.𝒜 ts :=
    fun p hp => hV p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
  have hss : s * s' ∈ X.𝒜 (d + d') := SetLike.mul_mem_graded hs.2 hs'.2
  have hFd := (hGr k X F hF).2.1 d
  have hP14 := (hGr k X _ hFd).2.2 d' s' hs'.2
  have hP25 := (hGr k X F hF).2.2 (d + d') (s * s') hss
  have hP36 := (hGr k X F hF).2.2 d s hs.2
  have g2 := product_kernel_to_kernel_isGraded X.𝒜 F s s' d d' hF hs'.2
  have g3 := kernel_to_shift_quotient_isGraded F s s' d
  have g4 := quotient_to_product_quotient_isGraded X.𝒜 F s s' d hF hs.2
  have hI2 := ((hGr k X _ hP36.2).1 _ (g2.range_hom hP25.2.internal)).1
  have hI3 := ((hGr k X _ hP14.1).1 _ (g3.range_hom hP36.2.internal)).1
  have hI4 := ((hGr k X _ hP25.1).1 _ (g4.range_hom hP14.1.internal)).1
  have a2 : admitted X.𝒜 ts (F.ann (s * s') (d + d')).Ann :=
    admissible_tail_of_cons_mem_ideal X.𝒜 hA (ann_le_sub F _) (mul_mem_annihilator_product_kernel F s s' d d')
  have a3 : admitted X.𝒜 ts (F.ann s d).Ann :=
    admissible_tail_of_cons_mem_ideal X.𝒜 hA (ann_le_sub F _) (mul_mem_annihilator_kernel F s s' d)
  have a4 : admitted X.𝒜 ts ((F.shift d).quot s').Ann :=
    admissible_tail_of_cons_mem_ideal X.𝒜 hA (ann_le_quo (F.shift d) _) (mul_mem_annihilator_shift_quotient F s s' d)
  have a5 : admitted X.𝒜 ts (F.quot (s * s')).Ann :=
    admissible_tail_of_cons_mem_ideal X.𝒜 hA (ann_le_quo F _) (mul_mem_annihilator_product_quotient F s s')
  have e2 := hE1 k X ts _ _ _ hVt hP14.2 hP25.2 hI2
    (sesOfExact (phi1 F s s' d d') (phi2 F s s' d d') (kernel_inclusion_product_injective F s s' d d')
      (kernel_inclusion_product_exact F s s' d d') (kernel_inclusion_grading_comap F s s' d d') g2 hP25.2.internal hP36.2.internal) a2
  have e3 := hE1 k X ts _ _ _ hVt hI2 hP36.2 hI3
    (sesOfKer _ (phi3 F s s' d) (ker3 F s s' d d') g3 hP36.2.internal hP14.1.internal) a3
  have e4 := hE1 k X ts _ _ _ hVt hI3 hP14.1 hI4
    (sesOfKer _ (phi4 F s s' d) (ker4 F s s' d) g4 hP14.1.internal hP25.1.internal) a4
  have e5 := hE1 k X ts _ _ _ hVt hI4 hP25.1 hP36.1 (ses5 F s s' d) a5
  filter_upwards [e2, e3, e4, e5] with m h2 h3 h4 h5
  show chi ts (F.quot (s * s')) m - chi ts (F.ann (s * s') (d + d')) m =
    (chi ts (F.quot s) m - chi ts (F.ann s d) m) +
      (chi ts ((F.shift d).quot s') m - chi ts ((F.shift d).ann s' d') m)
  linarith
end Formalism.MainNotions.V.Pf.V2.Calc
