-- Prove2me | solution 1 for GlobalTheory.RowLaw.GoodPair.logInt_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:56:24.205926+00:00
-- url     : https://prove2.me/submissions/def22945-5fff-4ad7-adfa-f48a33ac98cc

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FrobeniusMemTypicalCurveSet
import Definitions.hex_c1.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntSOfMulEqOne
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GoodCurvesPairingMemMaxIdeal
import Theorems.hex_2f.hex_c2.Thm_GlobalTheory_RowLaw_GoodPair_mm_add
import Theorems.hex_8b.hex_1f.Thm_GlobalTheory_RowLaw_GoodPair_mm_zero
import Theorems.hex_9e.hex_22.Thm_GlobalTheory_RowLaw_GoodPair_mm_neg
import Theorems.hex_7a.hex_28.Thm_GlobalTheory_RowLaw_GoodPair_mm_mul
import Theorems.hex_14.hex_4a.Thm_GlobalTheory_RowLaw_GoodPair_mm_or
import Theorems.hex_98.hex_f3.Thm_GlobalTheory_RowLaw_GoodPair_mm_l
import Theorems.hex_c6.hex_7b.Thm_GlobalTheory_RowLaw_GoodPair_mm_sum
import Theorems.hex_94.hex_65.Thm_GlobalTheory_RowLaw_GoodPair_mm_of_pow
import Theorems.hex_68.hex_17.Thm_GlobalTheory_RowLaw_GoodPair_not_mm_natCast
import Theorems.hex_ac.hex_d2.Thm_GlobalTheory_RowLaw_GoodPair_ordGe_mono
import Theorems.hex_80.hex_40.Thm_GlobalTheory_RowLaw_GoodPair_mvExp_sub
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_2f.hex_6e.Thm_GlobalTheory_RowLaw_GoodPair_weight_wv
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_RowLaw_GoodPair_coeff_pow_lead
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_b5.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_RawChart_add_mem
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_0a.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_VF_l_ne_zero
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_e9.hex_54.Thm_GlobalTheory_RowLaw_AddCurve_intS_one
import Theorems.hex_9e.hex_51.Thm_GlobalTheory_RowLaw_AddCurve_intS_pow
import Theorems.hex_b5.hex_33.Thm_GlobalTheory_RowLaw_CvEnd_intS_one
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_RowLaw_CvEnd_ordGe_pow
import Theorems.hex_b0.hex_0c.Thm_GlobalTheory_RowLaw_CvGroup_add_mem
import Theorems.hex_6e.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_log_exp
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd GlobalTheory.RowVal MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GoodPair
variable {C : Type} [Field C]
variable {τ : Type} {V : VF C}
namespace GlobalTheory.RowLaw.GoodPair
theorem _root_.solution [CharZero C] {p : ℕ} {f : MvPowerSeries (Fin 2) C} (hL : f ∈ logInt V (Fin 2))
    (hf : f ∈ ordGe C (wv 0) p) (hf' : f ∈ ordGe C (wv 1) 1)
    (h : V.MM ((V.l : C) * coeff (ee (V.l * p) V.l) f)) : V.MM (coeff (ee p 1) f) := by
  have hl := V.l_prime
  set F := mvExp f - 1 with hFdef
  have hFe : F = (mvExp f - 1 - f) + f := by rw [hFdef]; ring
  have hF : F ∈ ordGe C (wv 0) p := by
    rw [hFe]; exact Submodule.add_mem _ (ordGe_mono (by omega) (mvExp_sub hL.1 hf)) hf
  have hF' : F ∈ ordGe C (wv 1) 1 := by
    rw [hFe]; exact Submodule.add_mem _ (ordGe_mono (by omega) (mvExp_sub hL.1 hf')) hf'
  have hc : coeff (ee p 1) F = coeff (ee p 1) f := by
    rw [hFe, map_add, mvExp_sub hL.1 hf' _ (by rw [weight_wv]; simp), zero_add]
  have hFi : IntS V F := fun e => by
    rw [hFdef, map_sub]; exact (hL.2 e).sub (GlobalTheory.RowVal.intS_one e)
  have hF0 : constantCoeff F = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact hF' 0 (by simp)
  have hlog : PowerSeries.subst F (PowerSeries.log C) = f := by
    rw [hFdef, mvExp_eq_subst hL.1]; exact ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.log_exp hL.1
  rw [← hlog, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hF0),
    finsum_eq_sum_of_support_subset (s := Finset.range (V.l + 1)), Finset.sum_range_succ, mul_add] at h
  · have h1 : V.MM ((V.l : C) * ∑ k ∈ Finset.range V.l,
        PowerSeries.coeff k (PowerSeries.log C) • coeff (ee (V.l * p) V.l) (F ^ k)) := by
      rw [Finset.mul_sum]
      refine mm_sum _ fun k hk => ?_
      rw [PowerSeries.coeff_log]
      split_ifs with hk0
      · simpa using mm_zero
      · have hkc : (k : C) ≠ 0 := Nat.cast_ne_zero.2 hk0
        refine (mm_or (a := (k : C)) ?_).resolve_left
          (not_mm_natCast (Nat.pos_of_ne_zero hk0) (Finset.mem_range.1 hk))
        have hm := mm_mul (V := V) mm_l ((VF.Ge.one.neg.pow (k + 1)).mul_int
          (AddCurve.intS_pow hFi k (ee (V.l * p) V.l)))
        convert hm using 1
        simp only [smul_eq_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]
        field_simp
    have h2 := mm_add h (mm_neg h1)
    rw [add_comm, neg_add_cancel_left, PowerSeries.coeff_log, if_neg hl.ne_zero] at h2
    have h3 := coeff_pow_lead hF hF' V.l
    rw [mul_one] at h3
    rw [h3, hc] at h2
    have h4 := mm_mul h2 (VF.Ge.one.neg.pow (V.l + 1))
    apply mm_of_pow (n := V.l)
    convert h4 using 1
    have hlc : (V.l : C) ≠ 0 := VF.l_ne_zero
    simp only [smul_eq_mul, map_div₀, map_pow, map_neg, map_one, map_natCast]
    field_simp
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    simp
  · intro k hk
    rw [Function.mem_support] at hk
    by_contra hk'
    apply hk
    have h1 : V.l < k := by simpa using hk'
    rw [ordGe_pow hF' k _ (by rw [weight_wv]; simpa using h1), smul_zero]
end GlobalTheory.RowLaw.GoodPair
