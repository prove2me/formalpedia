-- Prove2me | solution 1 for BoundedPrimeGap.contour_tendsto_mellinInv
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T10:48:26.431425+00:00
-- url     : https://prove2.me/submissions/95d31c57-2fb1-4b3b-8abf-8e5e7a130828

import Mathlib
import Definitions.hex_71.hex_6d.Def_ZhangMellinKernel_v1

open Filter Topology Set MeasureTheory Complex Real Asymptotics
open scoped Interval BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
open BoundedPrimeGap

lemma zhKernel_zero_eq :
    zhKernel 0 = (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) := by
  funext t
  simp [zhKernel]

/-- Local integrability on (0,∞). -/
lemma zhKernel_locallyIntegrable (m : ℕ) : LocallyIntegrableOn (zhKernel m) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hKcompact
  have hcont : ContinuousOn (fun t : ℝ => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) K := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hK ht)
    fun_prop (disch := aesop)
  rw [show zhKernel m = (Set.Ioc (0 : ℝ) 1).indicator
        (fun t => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) by rfl]
  rw [integrableOn_indicator_iff measurableSet_Ioc]
  have hEq : Ioc (0 : ℝ) 1 ∩ K = Icc (0 : ℝ) 1 ∩ K := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1.1.le, hx.1.2⟩, hx.2⟩
    · intro hx
      exact ⟨⟨lt_of_le_of_ne' hx.1.1 (ne_of_gt (hK hx.2)), hx.1.2⟩, hx.2⟩
  rw [hEq]
  exact (hcont.mono (inter_subset_right)).integrableOn_compact
    (hKcompact.inter_left isClosed_Icc)

/-- At infinity the kernel is eventually zero (supported in (0,1]). -/
lemma zhKernel_isBigO_top (m : ℕ) {a : ℝ} :
    zhKernel m =O[atTop] (fun t : ℝ => t ^ (-a)) := by
  refine (isBigO_zero (fun t : ℝ => t ^ (-a)) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  simp [zhKernel, show ¬ t ∈ Ioc (0 : ℝ) 1 from by intro h; exact (not_le_of_gt ht) h.2]

/-- At 0+ the kernel is O(t^{-b}) for b>0, from |log t|^m = o(t^{-b}). -/
lemma zhKernel_isBigO_zero (m : ℕ) {b : ℝ} (hb : 0 < b) :
    zhKernel m =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
  have hlittle : (fun t : ℝ => |Real.log t| ^ m) =o[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (s := -b) (m : ℝ) (by linarith))
  have hbig : (fun t : ℝ => (Nat.factorial m : ℝ)⁻¹ * |Real.log t| ^ m) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ (-b)) := (hlittle.const_mul_left _).isBigO
  have hnorm : (fun t : ℝ => ‖zhKernel m t‖) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    refine hbig.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have htlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
    simp [zhKernel, ht, abs_of_nonpos htlog, inv_mul_eq_div]
  exact isBigO_norm_left.mp hnorm

/-- Base case: m=0 Mellin transform is 1/s. -/
lemma mellin_zhKernel_zero (s : ℂ) (hs : 0 < s.re) : mellin (zhKernel 0) s = 1 / s := by
  rw [zhKernel_zero_eq]
  exact (hasMellin_one_Ioc hs).2

/-- Main: Mellin transform of the log-power kernel is 1/s^(m+1). -/
lemma mellin_zhKernel (m : ℕ) (s : ℂ) (hs : 0 < s.re) :
    mellin (zhKernel m) s = 1 / s ^ (m + 1) := by
  induction m generalizing s with
  | zero => simpa using mellin_zhKernel_zero s hs
  | succ m ih =>
      let a : ℝ := s.re + 1
      let b : ℝ := s.re / 2
      have hb : b < s.re := by dsimp [b]; linarith
      have hbpos : 0 < b := by dsimp [b]; linarith
      have ha : s.re < a := by dsimp [a]; linarith
      have hderiv := mellin_hasDerivAt_of_isBigO_rpow
        (f := zhKernel m) (s := s) (a := a) (b := b)
        (zhKernel_locallyIntegrable m) (zhKernel_isBigO_top m) ha
        (zhKernel_isBigO_zero m hbpos) hb
      have hs0 : s ≠ 0 := by intro h; subst s; simp at hs
      have hderivH : HasDerivAt (fun z : ℂ => 1 / z ^ (m + 1))
          (-(m + 1 : ℂ) / s ^ (m + 2)) s := by
        have hp := (hasDerivAt_const (x := s) (c := (1 : ℂ))).div
          ((hasDerivAt_id s).pow (m + 1)) (pow_ne_zero (m + 1) hs0)
        simp only [Pi.pow_apply, id_eq, Nat.cast_add, Nat.cast_one,
          show m + 1 - 1 = m by omega] at hp
        have hval : (0 * s ^ (m + 1) - 1 * ((m + 1 : ℂ) * s ^ m * 1)) /
              (s ^ (m + 1)) ^ 2 = -(m + 1 : ℂ) / s ^ (m + 2) := by
          field_simp [hs0]
          ring
        rw [hval] at hp
        rw [show (fun z : ℂ => 1 / z ^ (m + 1)) = ((fun _ : ℂ => 1) / id ^ (m + 1)) by
          funext z
          rfl]
        exact hp
      have hrad : 0 < min b (a - s.re) := by apply lt_min <;> dsimp [b, a] <;> linarith
      have hev : (fun z : ℂ => mellin (zhKernel m) z) =ᶠ[𝓝 s]
          (fun z : ℂ => 1 / z ^ (m + 1)) := by
        filter_upwards [Metric.ball_mem_nhds s hrad] with z hz
        apply ih
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hre : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa only [sub_re] using Complex.abs_re_le_norm (z - s)
        have hzlt : |z.re - s.re| < min b (a - s.re) := lt_of_le_of_lt hre hz
        have hzlow : -b < z.re - s.re :=
          lt_of_le_of_lt (neg_le_neg (min_le_left b (a - s.re))) (neg_lt_of_abs_lt hzlt)
        linarith
      have hderivF : HasDerivAt (mellin (zhKernel m))
          (mellin (fun t : ℝ => Real.log t • zhKernel m t) s) s := hderiv.2
      have hDFeq : mellin (fun t : ℝ => Real.log t • zhKernel m t) s =
          -(m + 1 : ℂ) / s ^ (m + 2) := by
        have hc : HasDerivAt (fun z : ℂ => 1 / z ^ (m + 1))
            (mellin (fun t : ℝ => Real.log t • zhKernel m t) s) s :=
          hderivF.congr_of_eventuallyEq hev.symm
        exact hc.unique hderivH
      have hlogfun : (fun t : ℝ => Real.log t • zhKernel m t) =
          (fun t : ℝ => (-(m + 1 : ℂ)) • zhKernel (m + 1) t) := by
        funext t
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · simp [zhKernel, ht, Algebra.smul_def]
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          have hf : (Nat.factorial m : ℂ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero m
          have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          field_simp [hf, hm1]
          ring
        · simp [zhKernel, ht]
      have hlogMellin : mellin (fun t : ℝ => Real.log t • zhKernel m t) s =
          -(m + 1 : ℂ) * mellin (zhKernel (m + 1)) s := by
        rw [hlogfun]
        simpa [smul_eq_mul] using mellin_const_smul (zhKernel (m + 1)) s (-(m + 1 : ℂ))
      have hcancel : (-(m + 1 : ℂ)) ≠ 0 := by
        apply neg_ne_zero.mpr
        exact_mod_cast Nat.succ_ne_zero m
      have heq : -(m + 1 : ℂ) * mellin (zhKernel (m + 1)) s =
          -(m + 1 : ℂ) * (1 / s ^ (m + 2)) := by
        rw [← hlogMellin, hDFeq]
        ring
      exact mul_left_cancel₀ hcancel heq

/-- Vertical integrability of the high-order kernel 1/s^(m+1) on the line Re s = c.
    Here m ≥ 1 so the exponent m+1 > 2 gives decay faster than 1/y^2. -/
lemma verticalIntegrable_inv_pow (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c) :
    Complex.VerticalIntegrable (fun s : ℂ => 1 / s ^ (m + 1)) c := by
  rw [Complex.VerticalIntegrable]
  have hm1 : (1 : ℝ) < (m : ℝ) + 1 := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    linarith
  have hm1' : (Module.finrank ℝ ℝ : ℝ) < (m : ℝ) + 1 := by simpa using hm1
  have hg0 : Integrable (fun y : ℝ => ((1 : ℝ) + y ^ 2) ^ (-((m : ℝ) + 1) / 2)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := (m : ℝ) + 1) hm1')
  let δ : ℝ := min 1 (c ^ 2)
  have hδpos : 0 < δ := by dsimp [δ]; exact lt_min zero_lt_one (sq_pos_of_pos hc)
  have hg : Integrable (fun y : ℝ => δ ^ (-((m : ℝ) + 1) / 2) *
      ((1 : ℝ) + y ^ 2) ^ (-((m : ℝ) + 1) / 2)) := hg0.const_mul _
  refine hg.mono' ?_ ?_
  · measurability
  · filter_upwards [] with y
    have hcsq : δ ≤ c ^ 2 := by dsimp [δ]; exact min_le_right _ _
    have hδone : δ ≤ 1 := by dsimp [δ]; exact min_le_left _ _
    have hy2nonneg : 0 ≤ y ^ 2 := sq_nonneg y
    have hδy : δ * y ^ 2 ≤ y ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hδone hy2nonneg
    have hbase : δ * (1 + y ^ 2) ≤ c ^ 2 + y ^ 2 := by
      nlinarith
    have hbasepos : 0 < δ * (1 + y ^ 2) := by positivity
    let z : ℂ := (c : ℂ) + (y : ℂ) * I
    have hzcomplex : z ≠ 0 := by
      intro hz0
      have hre := congrArg Complex.re hz0
      dsimp [z] at hre
      simp at hre
      linarith
    have hnormsq : ‖z‖ ^ 2 = c ^ 2 + y ^ 2 := by
      dsimp [z]
      rw [Complex.sq_norm]
      simp [Complex.normSq_apply]
      ring
    have hc2y2pos : 0 < c ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_pos hc, sq_nonneg y]
    have hnormpow : ‖z‖ ^ (m + 1) = (c ^ 2 + y ^ 2) ^ (((m : ℝ) + 1) / 2) := by
      have hsqrt : ‖z‖ = Real.sqrt (c ^ 2 + y ^ 2) := by
        calc
          ‖z‖ = |‖z‖| := (abs_of_nonneg (norm_nonneg z)).symm
          _ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq_eq_abs ‖z‖).symm
          _ = Real.sqrt (c ^ 2 + y ^ 2) := by rw [hnormsq]
      rw [hsqrt, Real.sqrt_eq_rpow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc2y2pos)]
      congr 1
      push_cast
      ring
    have hexpneg : -((m : ℝ) + 1) / 2 ≤ 0 := by linarith
    calc
      ‖1 / ((c : ℂ) + (y : ℂ) * I) ^ (m + 1)‖
          = 1 / ‖z‖ ^ (m + 1) := by
              dsimp [z]
              rw [norm_div, norm_one, norm_pow]
      _ = 1 / (c ^ 2 + y ^ 2) ^ (((m : ℝ) + 1) / 2) := by rw [hnormpow]
      _ = (c ^ 2 + y ^ 2) ^ (-((m : ℝ) + 1) / 2) := by
              rw [one_div, ← Real.rpow_neg (le_of_lt hc2y2pos)]
              congr 1
              ring
      _ ≤ (δ * (1 + y ^ 2)) ^ (-((m : ℝ) + 1) / 2) := by
              exact Real.rpow_le_rpow_of_nonpos hbasepos hbase hexpneg
      _ = δ ^ (-((m : ℝ) + 1) / 2) * ((1 : ℝ) + y ^ 2) ^ (-((m : ℝ) + 1) / 2) := by
              rw [Real.mul_rpow (le_of_lt hδpos) (by positivity : 0 ≤ 1 + y ^ 2)]

/-- MellinConvergent of the kernel on the line Re s = c > 0. -/
lemma zhKernel_mellinConvergent (m : ℕ) (c : ℝ) (hc : 0 < c) :
    MellinConvergent (zhKernel m) (c : ℂ) := by
  exact mellinConvergent_of_isBigO_rpow
    (zhKernel_locallyIntegrable m)
    (zhKernel_isBigO_top (m := m) (a := c + 1)) (by norm_num)
    (zhKernel_isBigO_zero m (by linarith : 0 < c / 2)) (by simp; linarith)

/-- The kernel is continuous at any x in (0,1). -/
lemma zhKernel_continuousAt (m : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ContinuousAt (zhKernel m) x := by
  have hev : zhKernel m =ᶠ[𝓝 x]
      (fun t => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    simp [zhKernel, ht.1, ht.2.le]
  refine ContinuousAt.congr_of_eventuallyEq ?_ hev
  fun_prop (disch := aesop)

/-- Value of the kernel on (0,1). -/
lemma zhKernel_of_mem (m : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    zhKernel m x = ((-Real.log x) ^ m / (Nat.factorial m : ℝ) : ℂ) := by
  simp [zhKernel, hx0, hx1]

/-- On the line Re s = c > 0, the Mellin transform of the kernel equals 1/s^(m+1). -/
lemma mellin_zhKernel_on_line (m : ℕ) (c : ℝ) (hc : 0 < c) (y : ℝ) :
    mellin (zhKernel m) ((c : ℂ) + (y : ℂ) * I) =
      1 / ((c : ℂ) + (y : ℂ) * I) ^ (m + 1) := by
  apply mellin_zhKernel
  simp [hc]

/-- Mellin inversion of the explicit kernel 1/s^(m+1) at x in (0,1). -/
lemma mellinInv_kernel (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    mellinInv c (fun s : ℂ => 1 / s ^ (m + 1)) x =
      ((-Real.log x) ^ m / (Nat.factorial m : ℝ) : ℂ) := by
  -- (1) VerticalIntegrable for the actual Mellin transform, transferred from Phase B
  have hFf : VerticalIntegrable (mellin (zhKernel m)) c := by
    rw [Complex.VerticalIntegrable]
    have hb := verticalIntegrable_inv_pow m hm c hc
    rw [Complex.VerticalIntegrable] at hb
    refine hb.congr ?_
    filter_upwards [] with y
    symm
    exact mellin_zhKernel_on_line m c hc y
  -- (2) mellinInv_mellin_eq applied to the kernel
  have hMinv : mellinInv c (mellin (zhKernel m)) x = zhKernel m x :=
    mellinInv_mellin_eq c (zhKernel m) hx0 (zhKernel_mellinConvergent m c hc)
      hFf (zhKernel_continuousAt m hx0 hx1)
  -- (3) the explicit function agrees with mellin(kernel) on the integration line
  have hfun : mellinInv c (fun s : ℂ => 1 / s ^ (m + 1)) x =
      mellinInv c (mellin (zhKernel m)) x := by
    rw [mellinInv, mellinInv]
    congr 2
    funext y
    rw [mellin_zhKernel_on_line m c hc y]
  rw [hfun, hMinv, zhKernel_of_mem m hx0 hx1.le]

/-- The Mellin-inversion integrand is integrable: ‖x^{-(c+iy)}‖ = x^{-c} is a constant
    (x > 0), so integrability follows from Phase B. -/
lemma mellinInv_integrand_integrable (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx0 : 0 < x) :
    Integrable (fun y : ℝ => (x : ℂ) ^ (-(c + y * I)) * (1 / (c + y * I) ^ (m + 1))) := by
  have hb := verticalIntegrable_inv_pow m hm c hc
  rw [Complex.VerticalIntegrable] at hb
  -- ‖x^{-(c+iy)}‖ = x^{-c}, a constant; use mono' with the Phase B bound scaled
  have hg : Integrable (fun y : ℝ => x ^ (-c) * ‖1 / (c + y * I) ^ (m + 1)‖) :=
    hb.norm.const_mul (x ^ (-c))
  refine hg.mono' ?_ ?_
  · measurability
  · filter_upwards [] with y
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [neg_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    exact le_rfl

/-- The truncated interval integral of the Mellin-inversion integrand tends to the
    full Mellin inverse as T → ∞. -/

theorem solution (m : ℕ) (hm : 1 ≤ m) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun T : ℝ => (1 / (2 * Real.pi : ℂ)) *
        ∫ t in -T..T, (x : ℂ) ^ (-(c + t * I)) * (1 / (c + t * I) ^ (m + 1)))
      atTop (𝓝 ((-Real.log x) ^ m / (Nat.factorial m : ℝ) : ℂ)) := by
  have hint := mellinInv_integrand_integrable m hm c hc hx0
  have htend := intervalIntegral_tendsto_integral hint
    (tendsto_neg_atTop_atBot : Tendsto (fun T : ℝ => -T) atTop atBot) tendsto_id
  have hscaled : Tendsto (fun T : ℝ => (1 / (2 * Real.pi : ℂ)) *
        ∫ t in -T..T, (x : ℂ) ^ (-(c + t * I)) * (1 / (c + t * I) ^ (m + 1)))
      atTop (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        ∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) * (1 / (c + y * I) ^ (m + 1)))) := by
    simpa using htend.const_mul (1 / (2 * Real.pi : ℂ))
  have hscalar : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by norm_num
  have hmell : (1 / (2 * Real.pi : ℂ)) *
        ∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) * (1 / (c + y * I) ^ (m + 1)) =
      mellinInv c (fun s : ℂ => 1 / s ^ (m + 1)) x := by
    rw [mellinInv]
    simp_rw [smul_eq_mul]
    rw [hscalar]
    congr 1
  rw [hmell] at hscaled
  have hkern := mellinInv_kernel m hm c hc hx0 hx1
  rw [hkern] at hscaled
  exact hscaled
