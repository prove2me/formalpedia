-- Prove2me | solution 1 for BKMultiUnit.truncExp_beta_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:15:32.630493+00:00
-- url     : https://prove2.me/submissions/bbd837a8-ed34-4ba3-af8e-b87d20c8d6bf

import Theorems.hex_98.hex_c2.Thm_BKMultiUnit_lemma_4_4
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_9c.hex_14.Def_BKMultiUnit_betaDensity

open BKMultiUnit MeasureTheory Set ProbabilityTheory
open scoped ENNReal Nat

private lemma ipow (i j : ℕ) :
    (∫ x : ℝ in Icc 0 1, x^i * (1-x)^j) = (i.factorial : ℝ) * (j.factorial : ℝ) / ((i+j+1)! : ℝ) := by
  have h := beta_eq_betaIntegralReal (i+1) (j+1) (by positivity) (by positivity)
  rw [beta,Real.Gamma_nat_eq_factorial,Real.Gamma_nat_eq_factorial,
    show (i:ℝ)+1+(j+1) = (↑(i+j+1):ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] at h
  rw [h,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  push_cast
  simp only [add_sub_cancel_right,Complex.cpow_natCast]
  rw [← RCLike.re_to_complex,← integral_re]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    norm_cast
  · exact ((by fun_prop : Continuous (fun x : ℝ => (x : ℂ)^i * (1-x)^j))).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self

private lemma moments (i j : ℕ) :
    let m := i+1
    let N := i+j+1
    let c : ℝ := N * ((N-1).choose (m-1) : ℝ)
    (∫ x : ℝ in Icc 0 1, c * (x^i*(1-x)^j)) = 1 ∧
    (∫ x : ℝ in Icc 0 1, c * (x^(i+1)*(1-x)^j)) = (m : ℝ)/(N+1) := by
  dsimp only
  rw [integral_const_mul,integral_const_mul,ipow,ipow]
  simp only [Nat.add_sub_cancel]
  have hh : ((i+j).choose i : ℝ) * (i.factorial : ℝ) * (j.factorial : ℝ) = ((i+j)! : ℝ) := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j) : (i+j).choose i * i.factorial * j.factorial = (i+j).factorial)
  have he : i+1+j+1 = (i+j+1)+1 := by omega
  rw [he]
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  constructor <;> field_simp <;> linear_combination (norm := ring_nf) hh

private lemma dens_mass (a x y : ℝ) (ha : 0 ≤ a) (h : x ≤ y) :
    (∫⁻ v in Ico x y, ENNReal.ofReal (a * Real.exp (-a*v))) =
    ENNReal.ofReal (Real.exp (-a*x) - Real.exp (-a*y)) := by
  have hc : Continuous (fun v : ℝ => a * Real.exp (-a*v)) := by fun_prop
  have hi := (hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (α := ℝ) (a := x) (b := y))).mono_set Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun v => mul_nonneg ha (Real.exp_pos _).le),
    integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
  congr 1
  have hd (v : ℝ) : HasDerivAt (fun z : ℝ => -Real.exp (-a*z)) (a * Real.exp (-a*v)) v := by
    convert! (((hasDerivAt_id v).const_mul (-a)).exp.neg) using 1 <;> simp [mul_comm]
  simpa [sub_eq_add_neg,add_comm] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable x y)

private lemma exp_end {r : ℝ} (hr : 1 ≤ r) :
    Real.exp (-(Real.log r / r) * r) = 1/r := by
  have h : 0 < r := by linarith
  rw [neg_mul,div_mul_cancel₀ _ h.ne',Real.exp_neg,Real.exp_log h,one_div]

private lemma prob {r : ℝ} (hr : 1 ≤ r) : IsProbabilityMeasure (truncExp r) := by
  have hp : 0 < r := by linarith
  have ha : 0 ≤ Real.log r / r := div_nonneg (Real.log_nonneg hr) hp.le
  constructor
  simp only [truncExp,Measure.add_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [dens_mass _ _ _ ha hp.le,exp_end hr]
  simp only [mul_zero,Real.exp_zero]
  rw [← ENNReal.ofReal_add (by have := one_div_le_one_div_of_le zero_lt_one hr; linarith) (by positivity)]
  simp

private lemma tail {r : ℝ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 ≤ p) :
    truncExp r (Ici p) = if p ≤ r then ENNReal.ofReal (Real.exp (-(Real.log r / r)*p)) else 0 := by
  have hrp : 0 < r := by linarith
  have ha : 0 ≤ Real.log r / r := div_nonneg (Real.log_nonneg hr) hrp.le
  simp only [truncExp,Measure.add_apply,withDensity_apply _ measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Ici,smul_eq_mul]
  have hs : Ici p ∩ Ico 0 r = Ico p r := by ext x; simp; grind
  rw [hs]
  split_ifs with h
  · simp only [indicator_of_mem (show r ∈ Ici p from h),Pi.one_apply,mul_one]
    rw [dens_mass _ _ _ ha h]
    have hh : Real.exp (-(Real.log r / r)*r) ≤ Real.exp (-(Real.log r / r)*p) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha))
    rw [exp_end hr] at hh ⊢
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hh) (by positivity)]
    simp
  · simp [Ico_eq_empty_of_le (le_of_not_ge h),indicator_of_notMem (show r ∉ Ici p from h)]

private lemma tcdf {r : ℝ} (hr : 1 ≤ r) (v : ℝ) :
    1 - cdfLeft (truncExp r) v = ((truncExp r) (Ici v)).toReal := by
  let _ : IsProbabilityMeasure (truncExp r) := prob hr
  rw [← compl_Iio,measure_compl measurableSet_Iio (measure_ne_top _ _),measure_univ,ENNReal.toReal_sub_of_le prob_le_one (by simp)]
  rfl

private lemma vd {r : ℝ} (hr : 1 ≤ r) : IsValueDist (truncExp r) := by
  refine ⟨prob hr,?_⟩
  have h := tcdf hr 0
  rw [tail hr le_rfl,if_pos (by linarith : (0:ℝ) ≤ r)] at h
  simp only [mul_zero,Real.exp_zero,ENNReal.ofReal_one,ENNReal.toReal_one] at h
  let _ : IsProbabilityMeasure (truncExp r) := prob hr
  exact (ENNReal.toReal_eq_zero_iff _).mp (show cdfLeft (truncExp r) 0 = 0 by linarith) |>.resolve_right (measure_ne_top _ _)

private lemma quant {r x : ℝ} (hr : 1 < r) (hx : x ∈ Ioc (0:ℝ) 1) :
    upperQuantile (truncExp r) x = min r (-Real.log x / (Real.log r / r)) := by
  let a := Real.log r / r
  have hrp : 0 < r := by linarith
  have ha : 0 < a := div_pos (Real.log_pos hr) hrp
  have H {p : ℝ} (hp : 0 ≤ p) : cdfLeft (truncExp r) p ≤ 1-x ↔ p ≤ min r (-Real.log x / a) := by
    have h := tcdf hr.le p
    rw [tail hr.le hp] at h
    by_cases hpr : p ≤ r
    · rw [if_pos hpr, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
      change 1-cdfLeft (truncExp r) p = Real.exp (-a*p) at h
      rw [le_min_iff,and_iff_right hpr,le_div_iff₀ ha]
      have hlog := Real.log_le_iff_le_exp hx.1 (y := -a*p)
      constructor
      · intro hz
        have hb := hlog.mpr (show x ≤ Real.exp (-a*p) by linarith)
        nlinarith
      · intro hz
        have hb := hlog.mp (show Real.log x ≤ -a*p by nlinarith)
        linarith
    · simp [hpr] at h
      simp only [le_min_iff,hpr,false_and,iff_false,not_le]
      linarith [hx.1]
  have hmin : 0 ≤ min r (-Real.log x / a) := le_min hrp.le (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)) ha.le)
  have ub : ∀ p ∈ {v | cdfLeft (truncExp r) v ≤ 1-x}, p ≤ min r (-Real.log x / a) :=
    fun p hp => (le_total 0 p).elim (fun h => (H h).mp hp) (fun h => h.trans hmin)
  exact le_antisymm (csSup_le ⟨_,(H hmin).mpr le_rfl⟩ ub)
    (le_csSup ⟨_,ub⟩ ((H hmin).mpr le_rfl))

private lemma quant_piece {w x : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 1) :
    upperQuantile (truncExp (1/w)) x =
      (1/w) * (if x ≤ w then 1 else Real.log x / Real.log w) := by
  have hr : 1 < 1/w := (one_lt_div hw.1).mpr hw.2
  rw [quant hr hx,Real.log_div one_ne_zero hw.1.ne',Real.log_one,zero_sub]
  have hl := Real.log_neg hw.1 hw.2
  have he : -Real.log x / (-Real.log w / (1/w)) = 1/w * (Real.log x / Real.log w) := by simp [div_eq_mul_inv]; ring
  rw [he]
  split_ifs with h
  · rw [mul_one,min_eq_left]
    have HH : 1 ≤ Real.log x / Real.log w := (le_div_iff_of_neg hl).mpr (by simpa using Real.log_le_log hx.1 h)
    simpa using mul_le_mul_of_nonneg_left HH (one_div_nonneg.mpr hw.1.le)
  · rw [min_eq_right]
    have HH : Real.log x / Real.log w ≤ 1 := (div_le_iff_of_neg hl).mpr (by simpa using Real.log_le_log hw.1 (le_of_not_ge h))
    simpa using mul_le_mul_of_nonneg_left HH (one_div_nonneg.mpr hw.1.le)

private lemma beta_norm (n t : ℕ) (ht : 0 < t) :
    (∫ x in (0:ℝ)..1, betaDensity n t x) = 1 := by
  have pos : 0 < ∫ x in (0:ℝ)..1, x^n*(1-x)^(t-1) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous (fun x : ℝ => x^n*(1-x)^(t-1))).intervalIntegrable _ _) _ zero_lt_one
    intro x hx
    exact mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _)
  simp only [betaDensity,intervalIntegral.integral_div]
  exact div_self pos.ne'

private lemma beta_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (n t : ℕ) : 0 < betaDensity n t x := by
  apply div_pos (mul_pos (pow_pos hx.1 _) (pow_pos (sub_pos.mpr hx.2) _))
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((by fun_prop : Continuous (fun x : ℝ => x^n*(1-x)^(t-1))).intervalIntegrable _ _) _ zero_lt_one
  intro y hy
  exact mul_pos (pow_pos hy.1 _) (pow_pos (sub_pos.mpr hy.2) _)

private lemma closedForm (i j : ℕ) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    let n := i+1
    let t := j+1
    let p := betaDensity n t
    (revVCG n (n+t) (truncExp (1/w))).toReal =
      (n:ℝ)/w * (1 - (∫ x in w..1, p x) - (∫ x in w..1, -Real.log x*p x)/Real.log w) := by
  dsimp only
  let n := i+1
  let t := j+1
  let N := i+j+1
  let M := n+t
  let C : ℝ := (N:ℝ)*((N-1).choose (n-1):ℝ)
  let d (x : ℝ) := C * (x^i*(1-x)^j)
  let g (x : ℝ) := Real.log (max w x) / Real.log w
  let p := betaDensity n t
  have hn : 0 < n := by dsimp [n]; omega
  have ht : 0 < t := by dsimp [t]; omega
  have hm : (0:ℝ) < M := by dsimp [M]; positivity
  have hr : 1 < 1/w := (one_lt_div hw.1).mpr hw.2
  have hMN : M-1=N := by dsimp [M,n,t,N]; omega
  have hl := Real.log_neg hw.1 hw.2
  have hc : Continuous d := by dsimp [d]; fun_prop
  have hg : Continuous g := by
    apply Continuous.div_const
    exact (continuous_const.max continuous_id).log (fun x => (hw.1.trans_le (le_max_left _ x)).ne')
  have hpc : Continuous p := by change Continuous (fun x : ℝ => x^n*(1-x)^(t-1)/_); fun_prop
  have hgn {x : ℝ} (hx : x ≤ 1) : 0 ≤ g x :=
    div_nonneg_of_nonpos (Real.log_nonpos (hw.1.trans_le (le_max_left _ _)).le (max_le hw.2.le hx)) hl.le
  have hd (x : ℝ) : orderStatDensity n N x = d x := by
    simp [orderStatDensity,d,C,n,N,show i+j+1-(i+1)=j by omega]; ring
  have hdn {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ d x := by
    have := hx.1
    have := sub_nonneg.mpr hx.2
    dsimp [d,C]; positivity
  have coef : C * (∫ x in (0:ℝ)..1, x^n*(1-x)^j) = (n:ℝ)/M := by
    have H := (moments i j).2
    rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
    convert H using 2
    dsimp [M,n,t]; push_cast; ring
  have coef' (x : ℝ) : (M:ℝ)*d x*x = (n:ℝ)*p x := by
    have Hp := beta_pos ⟨by norm_num,by norm_num⟩ n t (x := (1/2:ℝ))
    dsimp [betaDensity,t] at Hp
    have hne : (∫ x in (0:ℝ)..1, x^n*(1-x)^j) ≠ 0 := by
      intro he
      simp [he] at Hp
    dsimp [p,betaDensity,t,d]
    rw [show x^n=x^i*x by simp [n,pow_succ]]
    field_simp [hne]
    have he := (eq_div_iff hm.ne').mp coef
    linear_combination (norm := ring_nf) (x^i*(1-x)^j*x)*he
  have hrev := (lemma_4_4 _ (vd hr.le) n M hn).1 (Or.inl (by dsimp [M]; omega))
  rw [hrev,hMN,orderStatLaw,if_pos (show n ≤ N by dsimp [n,N]; omega)]
  simp_rw [hd]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _]
  have H : (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (d x) * revenueCurve (truncExp (1/w)) x) =
      ENNReal.ofReal (∫ x in Icc 0 1, d x*(x*(1/w*g x))) := by
    have hi : IntegrableOn (fun x => d x*(x*(1/w*g x))) (Icc (0:ℝ) 1) volume :=
      (show Continuous _ from hc.mul (continuous_id.mul (continuous_const.mul hg))).continuousOn.integrableOn_compact isCompact_Icc
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => by
      have := hx.1
      exact mul_nonneg (hdn hx) (mul_nonneg hx.1 (mul_nonneg (one_div_nonneg.mpr hw.1.le) (hgn hx.2)))))]
    apply setLIntegral_congr_fun_ae measurableSet_Icc
    have nz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [nz] with x hne hx
    have hi : x ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 hne.symm,hx.2⟩
    rw [revenueCurve,if_pos (show 0 < x ∧ x ≤ 1 from hi),quant_piece hw hi,ENNReal.ofReal_mul (hdn hx)]
    by_cases h : x ≤ w
    · simp [g,h,max_eq_left h,hl.ne]
    · simp [g,h,max_eq_right (le_of_not_ge h)]
  change ((M:ℝ≥0∞) * (∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (d x) * revenueCurve (truncExp (1/w)) x)).toReal = _
  rw [H,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal]
  · rw [← integral_const_mul]
    have hpt (x : ℝ) : (M:ℝ)*(d x*(x*(1/w*g x))) = (n:ℝ)/w * (g x*p x) := by
      linear_combination (norm := ring_nf) (g x/w) * coef' x
    simp_rw [hpt]
    rw [integral_const_mul,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    have hy := (show Continuous (fun x => g x*p x) from hg.mul hpc).intervalIntegrable (μ := volume)
    have hz := hpc.intervalIntegrable (μ := volume)
    have lo : (∫ x in (0:ℝ)..w, g x*p x) = ∫ x in (0:ℝ)..w, p x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hw.1.le] at hx
      simp [g,max_eq_left hx.2,hl.ne]
    have up : (∫ x in w..1, g x*p x) = -(∫ x in w..1, -Real.log x*p x)/Real.log w := by
      rw [← intervalIntegral.integral_neg,← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hw.2.le] at hx
      dsimp [g]; rw [max_eq_right hx.1]; ring
    have hz' := intervalIntegral.integral_add_adjacent_intervals (hz 0 w) (hz w 1)
    rw [show (∫ x in (0:ℝ)..1,p x) = 1 from beta_norm n t ht] at hz'
    rw [← intervalIntegral.integral_add_adjacent_intervals (hy 0 w) (hy w 1),lo,up]
    change _ = 1 - (∫ x in w..1, p x) - (∫ x in w..1,-Real.log x*p x)/Real.log w
    linear_combination hz'
  · apply setIntegral_nonneg measurableSet_Icc
    intro x hx
    exact mul_nonneg (hdn hx) (mul_nonneg hx.1 (mul_nonneg (one_div_nonneg.mpr hw.1.le) (hgn hx.2)))

theorem solution (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (revVCG n (n+t) (truncExp (1/q))).toReal =
      (n:ℝ)/q * (1 - (∫ x in q..1, betaDensity n t x) -
        (∫ x in q..1, -Real.log x * betaDensity n t x) / Real.log q)  := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact closedForm i j hq
