-- Prove2me | solution 1 for DynThreshRD.discount_constant_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:46:03.222525+00:00
-- url     : https://prove2.me/submissions/016ab581-c770-49a8-aa31-e2539ef92196

import Definitions.hex_80.hex_6b.Def_DynThreshRD_DiscountConstants

set_option autoImplicit false

open MeasureTheory Filter Finset DynThreshRD
open scoped Topology

private lemma finite1 (x : ℝ) (n : ℕ) : C1 x n = ∑ i ∈ range (n+1), x^i := by
  unfold C1
  rw [tsum_eq_sum (s := range (n+1))]
  · apply sum_congr rfl
    intro i hi
    exact if_pos (ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))
  · intro i hi
    exact if_neg (fun h => hi (mem_range.mpr (Nat.lt_succ_of_le (ENat.natCast_le_natCast.mp h))))

private lemma finite2 (x : ℝ) (n : ℕ) :
    C2 x n = ∑ t ∈ range (n+1), (x^t * C1 x ((n-t : ℕ) : ℕ∞) / C1 x n)^2 := by
  unfold C2
  rw [tsum_eq_sum (s := range (n+1))]
  · apply sum_congr rfl
    intro t ht
    rw [if_pos (ENat.natCast_le_natCast.mpr (Nat.le_of_lt_succ (mem_range.mp ht))),
      ENat.natCast_sub, Nat.mul_comm, pow_mul, div_pow, mul_pow]
  · intro t ht
    exact if_neg (fun h => ht (mem_range.mpr (Nat.lt_succ_of_le (ENat.natCast_le_natCast.mp h))))

private lemma one1 (n : ℕ) : C1 1 n = (n : ℝ)+1 := by simp [finite1]

private lemma one2 (n : ℕ) :
    C2 1 n = (1 / ((n : ℝ) + 1) ^ 2) * ∑ j ∈ Icc 1 (n+1), ((j : ℕ) : ℝ)^2 := by
  have hI : Icc 1 (n+1) = Ico 1 (n+2) := by ext i; simp; omega
  have he : (∑ j ∈ Icc 1 (n+1), ((j : ℕ) : ℝ)^2) = ∑ j ∈ range (n+1), ((j : ℝ) + 1)^2 := by
    rw [hI, sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [finite2, he, ← sum_range_reflect (fun j => ((j : ℝ) + 1)^2) (n+1), mul_sum]
  apply sum_congr rfl
  intro t _
  rw [one1, one1, one_pow, one_mul, Nat.add_sub_cancel, div_pow, one_div, div_eq_mul_inv, mul_comm]

private lemma exact_sum (n : ℕ) : (1 / ((n : ℝ) + 1) ^ 2) *
    ∑ j ∈ Icc 1 (n+1), ((j : ℕ) : ℝ)^2 = ((n : ℝ)+2)*(2*(n : ℝ)+3)/(6*((n : ℝ)+1)) := by
  have hI : Icc 1 (n+1) = Ico 1 (n+2) := by ext i; simp; omega
  have he (m : ℕ) : (∑ j ∈ range m, (j : ℝ)^2) = (m : ℝ)*(m-1 : ℝ)*(2*m-1 : ℝ)/6 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [hI, sum_Ico_eq_sub _ (by omega), he, he]
  push_cast
  field_simp; ring

private lemma fixed (n : ℕ) : Tendsto (fun x : ℝ => C2 x n) (𝓝[<] 1) (𝓝 (C2 1 n)) := by
  have hc : ContinuousAt (fun x : ℝ => C2 x n) 1 := by
    simp_rw [finite2, finite1]
    have hne : (∑ i ∈ range (n+1), (1 : ℝ)^i) ≠ 0 := by simp; positivity
    fun_prop (disch := exact hne)
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma one_limit : Tendsto (fun n : ℕ => C2 1 n / ((n : ℝ)/3)) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := (((hi.const_mul 2).const_add 1).mul ((hi.const_mul 3).const_add 2)).div
    (((hi.const_add 1).const_mul 2)) (by norm_num)
  have e : (1 + 2 * (0:ℝ)) * (2 + 3 * 0) / (2 * (1 + 0)) = 1 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [one2, exact_sum]
  simp only [Pi.div_apply]
  field_simp; ring

private lemma geometric_power {g : ℕ → ℝ} {l : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)*(1-g n)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => g n ^ n) atTop (𝓝 (Real.exp (-l))) := by
  have h' : Tendsto (fun n : ℕ => (n : ℝ) * (g n - 1)) atTop (𝓝 (-l)) := by
    refine h.neg.congr (fun n => ?_); ring
  refine (Real.tendsto_one_add_pow_exp_of_tendsto h').congr ?_
  intro n; rw [show 1 + (g n - 1) = g n by ring]

private lemma tail_bounds {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) {n t : ℕ} (ht : t ≤ n) :
    x^n * C1 1 ((n-t : ℕ) : ℕ∞) ≤ x^t * C1 x ((n-t : ℕ) : ℕ∞) ∧
    x^t * C1 x ((n-t : ℕ) : ℕ∞) ≤ C1 1 ((n-t : ℕ) : ℕ∞) := by
  rw [finite1, finite1, mul_sum, mul_sum]
  constructor <;> apply sum_le_sum <;> intro i hi
  · rw [← pow_add, one_pow, mul_one]
    exact pow_le_pow_of_le_one hx hu (by have := mem_range.mp hi; omega)
  · rw [← pow_add, one_pow]
    exact pow_le_one₀ hx hu

private lemma comparison {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (n : ℕ) (hp : 0 < x^n) :
    (x^n)^2 * C2 1 n ≤ C2 x n ∧ C2 x n ≤ C2 1 n / (x^n)^2 := by
  have h := tail_bounds hx hu (Nat.zero_le n)
  simp only [Nat.sub_zero, pow_zero, one_mul] at h
  have h1 : 0 < C1 1 n := by rw [one1]; positivity
  have h2 := (mul_pos hp h1).trans_le h.1
  rw [finite2, finite2, mul_sum, Finset.sum_div]
  constructor <;> apply sum_le_sum <;> intro j hj
  · have b := tail_bounds hx hu (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [one_pow, one_mul, ← mul_pow, ← mul_div_assoc]
    apply pow_le_pow_left₀
    · rw [one1, one1]; positivity
    · refine div_le_div₀ ?_ b.1 h2 h.2
      exact (mul_nonneg hp.le (by rw [one1]; positivity)).trans b.1
  · have b := tail_bounds hx hu (Nat.le_of_lt_succ (mem_range.mp hj))
    rw [one_pow, one_mul, ← div_pow, show ∀ a b c : ℝ, a / b / c = a / (c*b) from fun _ _ _ => by ring]
    apply pow_le_pow_left₀
    · exact div_nonneg ((mul_nonneg hp.le (by rw [one1]; positivity)).trans b.1) h2.le
    · exact div_le_div₀ (by rw [one1]; positivity) b.2 (mul_pos hp h1) h.1

private lemma small_regime (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1)
    (h : Tendsto (fun n : ℕ => (n : ℝ)*(1-g n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => C2 (g n) n / ((n : ℝ)/3)) atTop (𝓝 1) := by
  have hp := geometric_power h
  rw [neg_zero, Real.exp_zero] at hp
  have h1 := (hp.pow 2).mul one_limit
  have h2 := one_limit.div (hp.pow 2) (by norm_num)
  norm_num only [one_pow, one_mul, div_one] at h1 h2
  refine h1.squeeze' h2 ?_ ?_
  · filter_upwards [hp.eventually (lt_mem_nhds zero_lt_one)] with n hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (comparison (hg n).1 (hg n).2 n hn).1 (by positivity)
  · filter_upwards [hp.eventually (lt_mem_nhds zero_lt_one)] with n hn
    rw [Pi.div_apply, div_right_comm]
    exact div_le_div_of_nonneg_right (comparison (hg n).1 (hg n).2 n hn).2 (by positivity)

private noncomputable def profile (l u : ℝ) := ((Real.exp (-l*u) - Real.exp (-l)) / (1 - Real.exp (-l)))^2

private lemma profile_eq (l : ℝ) : Jfun l = ∫ u in (0:ℝ)..1, profile l u := by
  unfold Jfun
  apply intervalIntegral.integral_congr
  intro u _
  have he : Real.exp (-2*l*u) = Real.exp (-l*u)^2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hf : Real.exp (-l*u) * Real.exp (-l*(1-u)) = Real.exp (-l) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold profile
  dsimp only
  rw [he, ← mul_pow, mul_sub, mul_one, hf, div_pow]

private lemma profile_cont (l : ℝ) : Continuous (profile l) := by unfold profile; fun_prop

private lemma jpos {l : ℝ} (hl : 0 < l) : 0 < Jfun l := by
  rw [profile_eq]
  refine intervalIntegral.integral_pos zero_lt_one (profile_cont l).continuousOn
    (fun _ _ => sq_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  have h : 0 < 1-Real.exp (-l) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  simp [profile, div_self h.ne']

private lemma integral_exp_linear {a : ℝ} (ha : a ≠ 0) :
    (∫ x in (0:ℝ)..1, Real.exp (a*x)) = (Real.exp a - 1) / a := by
  have h (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt (fun y => Real.exp (a*y) / a)
      (Real.exp (a*x)) x := by
    simpa only [mul_one, mul_div_cancel_right₀ _ ha] using
      (((hasDerivAt_id' x).const_mul a).exp.div_const a)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [mul_one, mul_zero, Real.exp_zero, sub_div]

private lemma j_closed (l : ℝ) (hl : 0 < l) :
    Jfun l = (1 - Real.exp (-l)) ^ (-2 : ℤ) *
      ((1 - Real.exp (-2 * l)) / (2 * l) - 2 * Real.exp (-l) * (1 - Real.exp (-l)) / l +
        Real.exp (-2 * l)) := by
  let z := Real.exp (-l)
  have he : z^2 = Real.exp (-2*l) := by
    unfold z; rw [sq, ← Real.exp_add]; congr 1; ring
  have h0 : IntervalIntegrable (fun u => Real.exp (-2*l*u)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : IntervalIntegrable (fun u => 2*z * Real.exp (-l*u)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hv : Jfun l = ∫ u in (0:ℝ)..1,
      (Real.exp (-2*l*u) - 2*z * Real.exp (-l*u) + z^2) / (1-z)^2 := by
    rw [profile_eq]
    apply intervalIntegral.integral_congr
    intro u _
    have hu : Real.exp (-2*l*u) = Real.exp (-l*u)^2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    unfold profile
    dsimp only
    rw [hu, div_pow]
    unfold z; ring
  rw [hv, intervalIntegral.integral_div, intervalIntegral.integral_add (h0.sub h1)
      intervalIntegrable_const, intervalIntegral.integral_sub h0 h1,
    intervalIntegral.integral_const_mul, integral_exp_linear (show -2*l ≠ 0 by linarith),
    integral_exp_linear (show -l ≠ 0 by linarith), intervalIntegral.integral_const, he, smul_eq_mul]
  unfold z
  rw [zpow_neg, zpow_ofNat]
  ring

private lemma exp_slope (u : ℝ) :
    Tendsto (fun l : ℝ => (Real.exp (-l*u)-1)/l) (𝓝[>] 0) (𝓝 (-u)) := by
  have h := (((hasDerivAt_id' (0:ℝ)).neg.mul_const u).exp).tendsto_slope.mono_left
    (nhdsGT_le_nhdsNE 0)
  simp only [Pi.neg_apply, neg_zero, zero_mul, Real.exp_zero, one_mul, neg_mul] at h
  refine h.congr fun l => ?_
  rw [slope_def_field]; simp [neg_mul]

private lemma j_limit : Tendsto Jfun (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have lim (u : ℝ) : Tendsto (fun l => profile l u) (𝓝[>] 0) (𝓝 ((1-u)^2)) := by
    have h := (((exp_slope u).sub (exp_slope 1)).div (exp_slope 1).neg (by norm_num)).pow 2
    rw [show ((-u - -1) / -(-1))^2 = (1-u)^2 by ring] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hl' : 0 < l := hl
    unfold profile
    simp only [Pi.div_apply]
    rw [mul_one, ← sub_div, ← neg_div, div_div_div_cancel_right₀ hl'.ne']
    ring
  have h0 : (∫ x in (0:ℝ)..1, (1-x)^2) = 1/3 := by
    have h : ∀ x : ℝ, (1-x)^2 = 1 - 2*x^1 + x^2 := fun x => by ring
    have h1 : IntervalIntegrable (fun x : ℝ => 2*x^1) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have h2 : IntervalIntegrable (fun x : ℝ => x^2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [h]
    rw [intervalIntegral.integral_add (intervalIntegrable_const.sub h1) h2,
      intervalIntegral.integral_sub intervalIntegrable_const h1, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  rw [← h0]
  simp_rw [show Jfun = fun l => ∫ u in (0:ℝ)..1, profile l u by funext; exact profile_eq _]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun l => (profile_cont l).aestronglyMeasurable) ?_ intervalIntegrable_const
    (ae_of_all _ fun u _ => lim u)
  filter_upwards [self_mem_nhdsWithin] with l hl
  have hl' : 0 < l := hl
  refine ae_of_all _ (fun u hu => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hu
  have he : Real.exp (-l) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu0 : Real.exp (-l) ≤ Real.exp (-l*u) := Real.exp_le_exp.mpr (by nlinarith [hu.2])
  have hu1 : Real.exp (-l*u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
  unfold profile
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ (div_nonneg (sub_nonneg.mpr hu0) (sub_nonneg.mpr he.le))
    ((div_le_one (sub_pos.mpr he)).mpr (by linarith))

private lemma geom_normal {x : ℝ} (hx : x ≠ 1) (n : ℕ) :
    C1 x n = (1 - x^(n+1))/(1-x) := by
  rw [finite1, geom_sum_eq hx, ← neg_div_neg_eq, neg_sub, neg_sub]

private lemma closed {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (n : ℕ) :
    C2 x n = ((1 - (x^(n+1))^2)/((1-x)*(1+x)) -
      2*x^(n+1)*(1-x^(n+1))/(1-x) + ((n:ℝ)+1)*(x^(n+1))^2) / (1-x^(n+1))^2 := by
  let z := x^(n+1)
  have hsub : 1-x ≠ 0 := (sub_pos.mpr hu).ne'
  have he : C2 x n = ∑ t ∈ range (n+1), ((x^2)^t - 2*z*x^t + z^2)/(1-z)^2 := by
    rw [finite2]
    apply sum_congr rfl
    intro t ht
    have hp : x ^ t * x ^ (n-t+1) = z := by
      rw [← pow_add, show t + (n-t+1) = n+1 by have := mem_range.mp ht; omega]
    rw [geom_normal hu.ne, geom_normal hu.ne, ← mul_div_assoc, div_div_div_cancel_right₀ hsub,
      mul_sub, mul_one, hp, div_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    change (x^t - z)^2 / (1-z)^2 = _
    ring
  have hx2 : x^2 < 1 := pow_lt_one₀ hx hu (by decide)
  rw [he, ← Finset.sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul, ← finite1, ← finite1, geom_normal hx2.ne,
    geom_normal hu.ne, ← pow_mul, Nat.mul_comm 2 (n+1), pow_mul]
  push_cast
  rw [show 1-x^2 = (1-x)*(1+x) by ring]
  unfold z; ring

private lemma middle_regime (l : ℝ) (hl : 0 < l) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1)
    (h : Tendsto (fun n : ℕ => (n : ℝ)*(1-g n)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => C2 (g n) n / ((n : ℝ)*Jfun l)) atTop (𝓝 1) := by
  let z := fun n : ℕ => g n ^ (n+1)
  have h0 : Tendsto (fun n => 1-g n) atTop (𝓝 0) := by
    refine (h.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h1 : Tendsto g atTop (𝓝 1) := by simpa using h0.const_sub 1
  have hz : Tendsto z atTop (𝓝 (Real.exp (-l))) := by
    simpa only [z, pow_succ, mul_one] using (geometric_power h).mul h1
  have hne := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))).ne'
  have hi : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hc := (((((hz.pow 2).const_sub 1).div (h.mul (h1.const_add 1)) (by positivity)).sub
    (((hz.const_mul 2).mul (hz.const_sub 1)).div h hl.ne')).add
    ((hi.const_add 1).mul (hz.pow 2))).div ((hz.const_sub 1).pow 2) (pow_ne_zero _ hne)
  have hlim : Tendsto (fun n : ℕ => C2 (g n) n / (n : ℝ)) atTop (𝓝 (Jfun l)) := by
    have hE : Real.exp (-2*l) = Real.exp (-l)^2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [j_closed l hl, hE, zpow_neg, zpow_ofNat]
    have hr : ((1 - Real.exp (-l)^2)/(l*(1+1)) - 2*Real.exp (-l)*(1-Real.exp (-l))/l +
        (1+0)*Real.exp (-l)^2)/(1-Real.exp (-l))^2 =
        ((1-Real.exp (-l))^2)⁻¹ * ((1-Real.exp (-l)^2)/(2*l) -
          2*Real.exp (-l)*(1-Real.exp (-l))/l + Real.exp (-l)^2) := by ring
    rw [← hr]
    refine hc.congr' ?_
    filter_upwards [h.eventually (lt_mem_nhds hl), eventually_gt_atTop (0:ℕ)] with n hdn hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hgn : g n < 1 := by nlinarith [show 0 < (n:ℝ)*(1-g n) from hdn, (hg n).2]
    rw [closed (hg n).1 hgn]
    unfold z
    simp only [Pi.div_apply]
    have hsub : 1 - g n ≠ 0 := (sub_pos.mpr hgn).ne'
    have hplus : 1 + g n ≠ 0 := by linarith [(hg n).1]
    have hz' : 1-g n^(n+1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ (hg n).1 hgn (by omega))).ne'
    field_simp
  have hr := hlim.div_const (Jfun l)
  rw [div_self (jpos hl).ne'] at hr
  refine hr.congr fun n => ?_
  ring

private lemma large_regime (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1)
    (h : Tendsto (fun n : ℕ => (n : ℝ)*(1-g n)) atTop atTop) :
    Tendsto (fun n : ℕ => C2 (g n) n * (1-g n^2)) atTop (𝓝 1) := by
  let z := fun n : ℕ => g n ^ (n+1)
  let d := fun n : ℕ => ((n : ℝ)+1)*(1-g n)
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop_mono _ h
    intro n
    unfold d
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hg n).2)
  have he (n : ℕ) : z n ≤ Real.exp (-d n) := by
    have h0 := (hg n).1
    have h1 : g n ≤ Real.exp (-(1-g n)) := by linarith [Real.add_one_le_exp (-(1-g n))]
    refine (pow_le_pow_left₀ h0 h1 (n+1)).trans_eq ?_
    rw [← Real.exp_nat_mul]; unfold d; push_cast; congr 1; ring
  have h0 (n) : 0 ≤ z n := pow_nonneg (hg n).1 _
  have h1 (n) : z n ≤ 1 := pow_le_one₀ (hg n).1 (hg n).2
  have hd' (n) : 0 ≤ d n := mul_nonneg (by positivity) (sub_nonneg.mpr (hg n).2)
  have hz : Tendsto z atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hd) h0 he
  have hdZ : Tendsto (fun n => d n * z n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hd) (fun i => mul_nonneg (hd' i) (h0 i)) ?_
    intro n
    simp only [Function.comp_apply, pow_one]
    exact mul_le_mul_of_nonneg_left (he n) (hd' n)
  have hl := (((hz.pow 2).const_sub 1).sub (hz.const_mul 4)).div ((hz.const_sub 1).pow 2) (by norm_num)
  have hu := (((hz.pow 2).const_sub 1).add (hdZ.const_mul 2)).div ((hz.const_sub 1).pow 2) (by norm_num)
  norm_num at hl hu
  have hb : ∀ᶠ n in atTop,
      (1-z n ^ 2 - 4 * z n) / (1-z n)^2 ≤ C2 (g n) n * (1-g n^2) ∧
      C2 (g n) n * (1-g n^2) ≤ (1-z n ^ 2 + 2 * (d n * z n))/(1-z n)^2 := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with n hdn
    have hn : g n < 1 := by
      by_contra! hn
      have e := le_antisymm (hg n).2 hn
      simp [d, e] at hdn
    have hsub : 1-g n ≠ 0 := (sub_pos.mpr hn).ne'
    have hp : 1 + g n ≠ 0 := by linarith [(hg n).1]
    have hep : C2 (g n) n * (1-g n^2) =
        (1-z n^2 - 2*z n*(1-z n)*(1+g n) + d n*z n^2*(1+g n))/(1-z n)^2 := by
      rw [closed (hg n).1 hn, show 1 - g n^2 = (1-g n)*(1+g n) by ring]
      unfold d z
      have hz' : 1-g n^(n+1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ (hg n).1 hn (by omega))).ne'
      field_simp
    have h1' : 0 ≤ 1 + g n := by linarith [(hg n).1]
    have h2' : 1 + g n ≤ 2 := by linarith [(hg n).2]
    have h3 : 2*z n*(1-z n)*(1+g n) ≤ 4*z n := by
      have hu' := mul_le_mul (sub_le_self (1:ℝ) (h0 n)) h2' h1' zero_le_one
      linarith [mul_le_mul_of_nonneg_left hu' (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h0 n))]
    have h4 : d n*z n^2*(1+g n) ≤ 2*(d n*z n) := by
      have hs : z n ^ 2 ≤ z n := by nlinarith [h0 n, h1 n]
      have hu' := mul_le_mul hs h2' h1' (h0 n)
      linarith [mul_le_mul_of_nonneg_left hu' (hd' n)]
    rw [hep]
    constructor <;> apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    · linarith [mul_nonneg (mul_nonneg (hd' n) (sq_nonneg (z n))) h1']
    · linarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h0 n))
        (sub_nonneg.mpr (h1 n))) h1']
  exact hl.squeeze' hu (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem solution :
    (∀ T : ℕ,
      Tendsto (fun γ : ℝ => C2 γ (T : ℕ∞)) (𝓝[<] 1)
        (𝓝 ((1 / ((T : ℝ) + 1) ^ 2) * ∑ j ∈ Icc 1 (T + 1), ((j : ℕ) : ℝ) ^ 2)) ∧
      (1 / ((T : ℝ) + 1) ^ 2) * ∑ j ∈ Icc 1 (T + 1), ((j : ℕ) : ℝ) ^ 2 =
        ((T : ℝ) + 2) * (2 * (T : ℝ) + 3) / (6 * ((T : ℝ) + 1))) ∧
    (∀ g : ℕ → ℝ, (∀ T, 0 ≤ g T ∧ g T ≤ 1) →
      Tendsto (fun T : ℕ => (T : ℝ) * (1 - g T)) atTop (𝓝 0) →
      Tendsto (fun T : ℕ => C2 (g T) (T : ℕ∞) / ((T : ℝ) / 3)) atTop (𝓝 1)) ∧
    (∀ l : ℝ, 0 < l → ∀ g : ℕ → ℝ, (∀ T, 0 ≤ g T ∧ g T ≤ 1) →
      Tendsto (fun T : ℕ => (T : ℝ) * (1 - g T)) atTop (𝓝 l) →
      Tendsto (fun T : ℕ => C2 (g T) (T : ℕ∞) / ((T : ℝ) * Jfun l)) atTop (𝓝 1)) ∧
    (∀ l : ℝ, 0 < l →
      Jfun l = (1 - Real.exp (-l)) ^ (-2 : ℤ) *
        ((1 - Real.exp (-2 * l)) / (2 * l) - 2 * Real.exp (-l) * (1 - Real.exp (-l)) / l +
          Real.exp (-2 * l))) ∧
    (∀ g : ℕ → ℝ, (∀ T, 0 ≤ g T ∧ g T ≤ 1) →
      Tendsto (fun T : ℕ => (T : ℝ) * (1 - g T)) atTop atTop →
      Tendsto (fun T : ℕ => C2 (g T) (T : ℕ∞) * (1 - g T ^ 2)) atTop (𝓝 1)) ∧
    Tendsto Jfun (𝓝[>] 0) (𝓝 (1 / 3)) := by
  refine ⟨fun n => ?_, small_regime, middle_regime, j_closed, large_regime, j_limit⟩
  exact ⟨by rw [← one2]; exact fixed n, exact_sum n⟩
