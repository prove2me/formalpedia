-- Prove2me | solution 1 for BKMultiUnit.truncGP_model
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:50:55.49387+00:00
-- url     : https://prove2.me/submissions/10134f16-c9ec-4fb1-b528-1b876ade392d

import Definitions.hex_04.hex_87.Def_BKMultiUnit_truncGP
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Mathlib

open BKMultiUnit MeasureTheory Set SinglePointPricing.Det
open scoped ENNReal

private lemma ipareto {l c x y : ℝ} (hl : 0 < l) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∫⁻ z in Ico x y, ENNReal.ofReal (c/l*(c*z+1)^(-1/l-1))) =
      ENNReal.ofReal ((c*x+1)^(-1/l)-(c*y+1)^(-1/l)) := by
  have hbase {v : ℝ} (hv : x ≤ v) : 0 < c*v+1 := by nlinarith [mul_nonneg hc (hx.trans hv)]
  have Hc : ContinuousOn (fun z : ℝ => c/l*(c*z+1)^(-1/l-1)) (Icc x y) :=
    continuousOn_const.mul ((continuous_const.mul continuous_id |>.add continuous_const).continuousOn.rpow_const
      (fun _ h => Or.inl (hbase h.1).ne'))
  have hd (v : ℝ) (hv : v ∈ uIcc x y) :
      HasDerivAt (fun z : ℝ => -(c*z+1)^(-1/l)) (c/l*(c*v+1)^(-1/l-1)) v := by
    rw [uIcc_of_le hxy] at hv
    have H := ((((hasDerivAt_id v).const_mul c).add_const 1).rpow_const (p := -1/l) (Or.inl (hbase hv.1).ne')).neg
    apply H.congr_deriv; dsimp; ring
  have hi := Hc.integrableOn_compact (μ := volume) isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ico_subset_Icc_self)
    (ae_restrict_of_forall_mem measurableSet_Ico fun z hz => mul_nonneg (div_nonneg hc hl.le) (Real.rpow_nonneg (hbase hz.1).le _)),
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le hxy,intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le hxy])]
  congr 1; ring

private lemma endTail {l r : ℝ} (hl : 0 < l) (hr : 1 ≤ r) :
    ((r^l-1)/r*r+1)^(-1/l) = 1/r := by
  have hp : 0 < r := by linarith
  rw [div_mul_cancel₀ _ hp.ne',sub_add_cancel,← Real.rpow_mul hp.le,show l*(-1/l)=-1 by field_simp,Real.rpow_neg_one,one_div]

private lemma gp_coeff {l r : ℝ} (hl : 0 ≤ l) (hr : 1 ≤ r) : 0 ≤ (r^l-1)/r :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_rpow hr hl)) (by linarith)

private lemma gp_prob {l r : ℝ} (hl : 0 < l) (hr : 1 ≤ r) : IsProbabilityMeasure (truncGP l r) := by
  have hp : 0 < r := by linarith
  have hc := gp_coeff hl.le hr
  constructor
  simp only [truncGP,Measure.add_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [ipareto hl hc le_rfl hp.le,endTail hl hr]
  simp only [mul_zero,zero_add,Real.one_rpow]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr ((div_le_one hp).mpr hr)) (by positivity)]; simp

private lemma gp_tail {l r : ℝ} (hl : 0 < l) (hr : 1 ≤ r) {v : ℝ} (hv : 0 ≤ v) :
    truncGP l r (Ici v) = if v ≤ r then ENNReal.ofReal (((r^l-1)/r*v+1)^(-1/l)) else 0 := by
  let c := (r^l-1)/r
  have hc : 0 ≤ c := gp_coeff hl.le hr
  have hbase : 0 < c*v+1 := by nlinarith [mul_nonneg hc hv]
  simp only [truncGP,Measure.add_apply,withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici,smul_eq_mul]
  rw [show Ici v ∩ Ico 0 r = Ico v r by ext; simp; grind]
  split_ifs with h
  · simp only [indicator_of_mem (show r ∈ Ici v from h),Pi.one_apply,mul_one]
    rw [ipareto hl hc hv h]
    have hcomp : (c*r+1)^(-1/l) ≤ (c*v+1)^(-1/l) :=
      Real.rpow_le_rpow_of_nonpos hbase (by nlinarith only [mul_le_mul_of_nonneg_left h hc]) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hl.le)
    rw [show (c*r+1)^(-1/l) = 1/r from endTail hl hr] at hcomp ⊢
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hcomp) (by positivity)]; simp [c]
  · simp [Ico_eq_empty_of_le (le_of_not_ge h),indicator_of_notMem (show r ∉ Ici v from h)]

private lemma gp_valuation {l r : ℝ} (hl : 0 < l) (hr : 1 ≤ r) : IsValueDist (truncGP l r) := by
  let _ := gp_prob hl hr
  refine ⟨inferInstance,?_⟩
  have H := gp_tail hl hr (v := 0) le_rfl
  simp [show 0 ≤ r by linarith] at H
  rw [← compl_Ici,prob_compl_eq_one_sub measurableSet_Ici,H,tsub_self]

private lemma gp_regular {l r : ℝ} (hl : 0 < l) (hr : 1 ≤ r) : IsAlphaSR (1-l) (truncGP l r) := by
  let c := (r^l-1)/r
  have hc : 0 ≤ c := gp_coeff hl.le hr
  have hb {v : ℝ} (hv : 0 ≤ v) : 0 < c*v+1 := by nlinarith [mul_nonneg hc hv]
  have htail (v : ℝ) (hv : 0 ≤ v) : sf (truncGP l r) v = if v ≤ r then (c*v+1)^(-1/l) else 0 := by
    rw [sf,gp_tail hl hr hv]; split_ifs <;> simp [c,ENNReal.toReal_ofReal (Real.rpow_nonneg (hb hv).le _)]
  have HS : {v : ℝ | 0 ≤ v ∧ 0 < sf (truncGP l r) v} = Icc 0 r := by
    ext v; by_cases hv : 0 ≤ v <;> by_cases hr' : v ≤ r <;> simp [hv,hr',htail,Real.rpow_pos_of_pos]
    exact Real.rpow_pos_of_pos (hb hv) _
  have he (v : ℝ) (hv : v ∈ Icc 0 r) : GammaAInv (1-l) (sf (truncGP l r) v) = (c/l)*v := by
    rw [GammaAInv,if_neg (by linarith),sub_sub_cancel,htail v hv.1,if_pos hv.2,← Real.rpow_mul (hb hv.1).le,
      show (-1/l)*(-l)=1 by field_simp,Real.rpow_one]; ring
  rw [IsAlphaSR,HS]
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [he _ (convex_Icc (0:ℝ) r hx hy ha hb hab),he _ hx,he _ hy]
  simp only [smul_eq_mul]; ring_nf; rfl

private lemma gp_reserve {l r : ℝ} (hl : 0 < l) (hr : 1 ≤ r) (hg : (1-l)*r^l ≤ 1) (hl1 : l ≤ 1) :
    IsMonopolyReserve (truncGP l r) r := by
  have hrp : 0 < r := by linarith
  let _ := gp_prob hl hr
  let c := (r^l-1)/r
  have hc : 0 ≤ c := gp_coeff hl.le hr
  have hb {v : ℝ} (hv : 0 ≤ v) : 0 < c*v+1 := by nlinarith [mul_nonneg hc hv]
  have hsf (p : ℝ) : 1-cdfLeft (truncGP l r) p = (truncGP l r (Ici p)).toReal := by
    rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]; rfl
  let f (v : ℝ) := v*(c*v+1)^(-1/l)
  have hd (v : ℝ) (hv : 0 ≤ v) : HasDerivAt f (((c*v+1)^(-1/l-1)) * (1+c*v*(1-1/l))) v := by
    have H := (hasDerivAt_id v).mul ((((hasDerivAt_id v).const_mul c).add_const 1).rpow_const (p := -1/l) (Or.inl (hb hv).ne'))
    apply H.congr_deriv
    dsimp
    rw [show (c*v+1)^(-1/l)=(c*v+1)^(-1/l-1)*(c*v+1) by rw [← Real.rpow_add_one (hb hv).ne']; congr 1; ring]
    ring
  have hm : MonotoneOn f (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun v hv => (hd v hv.1).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv).1).differentiableAt.differentiableWithinAt)
    intro v hv
    have hv' := interior_subset hv
    rw [(hd v hv'.1).deriv]
    apply mul_nonneg (Real.rpow_nonneg (hb hv'.1).le _)
    have hcr : c*r=r^l-1 := div_mul_cancel₀ _ hrp.ne'
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv'.2 hc) (sub_nonneg.mpr hl1)
    rw [hcr] at H
    field_simp; nlinarith
  refine ⟨hrp.le,fun p hp => ?_⟩
  simp only [hsf,gp_tail hl hr hp,gp_tail hl hr hrp.le,if_pos le_rfl,ENNReal.toReal_ofReal (Real.rpow_nonneg (hb hrp.le).le _)]
  change p*(if p ≤ r then ENNReal.ofReal ((c*p+1)^(-1/l)) else 0).toReal ≤ r*(ENNReal.ofReal ((c*r+1)^(-1/l))).toReal
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hb hrp.le).le _)]
  split_ifs with h
  · rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hb hp).le _)]
    exact hm ⟨hp,h⟩ ⟨hrp.le,le_rfl⟩ h
  · simp; exact mul_nonneg hrp.le (Real.rpow_nonneg (hb hrp.le).le _)

theorem solution (lam r : ℝ) (hl : lam ∈ Set.Ioc (0:ℝ) 1) (hr : 1 ≤ r)
    (hu : lam < 1 → r ≤ (1-lam)^(-1/lam)) :
    truncGP lam r ∈ lambdaRegClass lam ∧ IsMonopolyReserve (truncGP lam r) r ∧
    ∀ v : ℝ, 0 ≤ v → truncGP lam r (Set.Ici v) =
      if v ≤ r then ENNReal.ofReal (((r^lam-1)/r*v+1)^(-1/lam)) else 0 := by
  have hr0 : 0 < r := by linarith
  have hg : (1-lam)*r^lam ≤ 1 := by
    rcases hl.2.lt_or_eq with h|h
    · have H := Real.rpow_le_rpow hr0.le (hu h) hl.1.le
      rw [← Real.rpow_mul (sub_nonneg.mpr h.le),show -1/lam*lam = -1 by field_simp [hl.1.ne'],Real.rpow_neg_one] at H
      rw [mul_comm,← le_div_iff₀ (sub_pos.mpr h),one_div]; exact H
    · simp [h]
  have hres := gp_reserve hl.1 hr hg hl.2
  refine ⟨⟨gp_valuation hl.1 hr,gp_regular hl.1 hr,r,?_,hres⟩,hres,fun v hv => gp_tail hl.1 hr hv⟩
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hm : 0 < truncGP lam r {r} := by
    simp only [truncGP,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton r),indicator_of_mem (mem_singleton r),Pi.one_apply,smul_eq_mul,mul_one]
    exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hr0)).trans_le le_add_self
  exact hm.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
