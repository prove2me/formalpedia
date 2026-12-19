-- Prove2me | solution 1 for ChoresWMMS.multiscale_chore_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:39:28.858913+00:00
-- url     : https://prove2.me/submissions/cce931f2-7a6b-48b8-98f0-b7e5f72eb45d

import Mathlib

open MeasureTheory Set

namespace MSC

variable (Φ : ℝ → ℝ) (p ρ : ℝ)

lemma half_line (hmono : Monotone Φ) (hρ : 0 < ρ) (hne : ∃ x, ρ * Φ x < p)
    (hhigh : ∃ x, p ≤ ρ * Φ x) (σ : ℝ) (_hσ : 0 ≤ σ) :
    volume {x : ℝ | ρ * Φ x < p ∧ p ≤ ρ * Φ (x + σ)} = ENNReal.ofReal σ := by
  set S := {x : ℝ | ρ * Φ x < p} with hS
  have hSne : S.Nonempty := hne
  obtain ⟨x0, hx0⟩ := hhigh
  have hbdd : BddAbove S := by
    refine ⟨x0, fun y hy => ?_⟩
    by_contra h
    push Not at h
    have := hmono h.le
    have : ρ * Φ x0 ≤ ρ * Φ y := mul_le_mul_of_nonneg_left this hρ.le
    simp only [hS, mem_ofPred_eq] at hy
    linarith
  set a := sSup S with ha
  have hle : ∀ y ∈ S, y ≤ a := fun y hy => le_csSup hbdd hy
  have hlt : ∀ x, x < a → x ∈ S := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hSne hx
    have := hmono hxy.le
    have : ρ * Φ x ≤ ρ * Φ y := mul_le_mul_of_nonneg_left this hρ.le
    simp only [hS, mem_ofPred_eq] at hy ⊢
    linarith
  have hsub1 : Ioo (a - σ) a ⊆ {x : ℝ | ρ * Φ x < p ∧ p ≤ ρ * Φ (x + σ)} := by
    intro x hx
    refine ⟨hlt x hx.2, ?_⟩
    by_contra h
    push Not at h
    have := hle (x + σ) h
    linarith [hx.1]
  have hsub2 : {x : ℝ | ρ * Φ x < p ∧ p ≤ ρ * Φ (x + σ)} ⊆ Icc (a - σ) a := by
    intro x hx
    refine ⟨?_, hle x hx.1⟩
    by_contra h
    push Not at h
    have := hlt (x + σ) (by linarith)
    simp only [hS, mem_ofPred_eq] at this
    linarith [hx.2]
  apply le_antisymm
  · calc volume _ ≤ volume (Icc (a - σ) a) := measure_mono hsub2
      _ = ENNReal.ofReal σ := by rw [Real.volume_Icc]; congr 1; ring
  · calc ENNReal.ofReal σ = volume (Ioo (a - σ) a) := by rw [Real.volume_Ioo]; congr 1; ring
      _ ≤ _ := measure_mono hsub1

/-- the per-point function `g` -/
noncomputable def g (σ x : ℝ) : ℝ :=
  p * (if Real.exp σ * Φ x < p then 1 else 0) - max (p - ρ * Φ (x + σ)) 0

lemma identity (hnn : ∀ x, 0 ≤ Φ x)
    (hgrow : ∀ x d, 0 ≤ d → Real.exp d * Φ x ≤ Φ (x + d)) (hρ : 1 < ρ) (hp : 0 < p)
    (σ : ℝ) (hσ : ρ ≤ Real.exp σ) (hσ0 : 0 ≤ σ) (x : ℝ) :
    0 ≤ g Φ p ρ σ x ∧
    g Φ p ρ σ x + p * (if p ≤ Real.exp σ * Φ x ∧ ρ * Φ x < p then 1 else 0)
      = p * (if ρ * Φ x < p ∧ p ≤ ρ * Φ (x + σ) then 1 else 0)
        + ρ * Φ (x + σ) * (if ρ * Φ (x + σ) < p then 1 else 0) := by
  have h1 : ρ * Φ x ≤ Real.exp σ * Φ x := mul_le_mul_of_nonneg_right hσ (hnn x)
  have h2 : Real.exp σ * Φ x ≤ Φ (x + σ) := hgrow x σ hσ0
  have h3 : Φ (x + σ) ≤ ρ * Φ (x + σ) := by nlinarith [hnn (x + σ)]
  unfold g
  by_cases ha : Real.exp σ * Φ x < p
  · have hb : ρ * Φ x < p := lt_of_le_of_lt h1 ha
    have hc : ¬ p ≤ Real.exp σ * Φ x := not_le.mpr ha
    by_cases hd : ρ * Φ (x + σ) < p
    · simp only [if_pos ha, if_pos hd, hc, false_and, if_false, not_le.mpr hd, and_false]
      rw [max_eq_left (by linarith)]
      constructor
      · nlinarith [hnn (x + σ)]
      · ring
    · push Not at hd
      simp only [if_pos ha, if_neg (not_lt.mpr hd), hc, false_and, if_false, hb, hd, and_self,
        if_true]
      rw [max_eq_right (by linarith)]
      constructor <;> [linarith; ring]
  · push Not at ha
    have hd : p ≤ ρ * Φ (x + σ) := le_trans ha (h2.trans h3)
    simp only [if_neg (not_lt.mpr ha), if_neg (not_lt.mpr hd), ha, true_and, hd, and_true]
    rw [max_eq_right (by linarith)]
    constructor
    · simp
    · split_ifs <;> ring



lemma int_exp_neg (a b : ℝ) (_hab : a ≤ b) :
    ∫ σ in a..b, Real.exp (-σ) = Real.exp (-a) - Real.exp (-b) := by
  rw [intervalIntegral.integral_comp_neg (fun x => Real.exp x), integral_exp]

lemma lint_exp_neg (a b c : ℝ) (hab : a ≤ b) (hc : 0 ≤ c) :
    ∫⁻ σ in Icc a b, ENNReal.ofReal (c * Real.exp (-σ))
      = ENNReal.ofReal (c * (Real.exp (-a) - Real.exp (-b))) := by
  have hint : IntegrableOn (fun σ => c * Real.exp (-σ)) (Icc a b) volume :=
    (by fun_prop : Continuous fun σ : ℝ => c * Real.exp (-σ)).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun σ => by positivity)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, int_exp_neg a b hab]

lemma int_mul_exp_neg (a b : ℝ) (hab : a ≤ b) :
    ∫ σ in a..b, σ * Real.exp (-σ) = (a + 1) * Real.exp (-a) - (b + 1) * Real.exp (-b) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun σ => -((σ + 1) * Real.exp (-σ))) (f' := fun σ => σ * Real.exp (-σ)) (a := a) (b := b)
    (fun x _ => by
      have h1 : HasDerivAt (fun σ : ℝ => σ + 1) 1 x := (hasDerivAt_id x).add_const 1
      have h2 : HasDerivAt (fun σ : ℝ => Real.exp (-σ)) (Real.exp (-x) * (-1)) x :=
        (hasDerivAt_neg x).exp
      have h3 : HasDerivAt (fun σ : ℝ => -((σ + 1) * Real.exp (-σ)))
          (-(1 * Real.exp (-x) + (x + 1) * (Real.exp (-x) * -1))) x := (h1.mul h2).neg
      exact h3.congr_deriv (by ring))
    ((by fun_prop : Continuous fun σ : ℝ => σ * Real.exp (-σ)).intervalIntegrable a b)
  rw [h]; ring

lemma lint_mul_exp_neg (a b c : ℝ) (hab : a ≤ b) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∫⁻ σ in Icc a b, ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (c * σ)
      = ENNReal.ofReal (c * ((a + 1) * Real.exp (-a) - (b + 1) * Real.exp (-b))) := by
  have heq : ∀ σ ∈ Icc a b, ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (c * σ)
      = ENNReal.ofReal (c * (σ * Real.exp (-σ))) := by
    intro σ hσ
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Icc heq]
  have hint : IntegrableOn (fun σ => c * (σ * Real.exp (-σ))) (Icc a b) volume :=
    (by fun_prop : Continuous fun σ : ℝ => c * (σ * Real.exp (-σ))).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint ?_]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const_mul, int_mul_exp_neg a b hab]
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun σ hσ => by
      have : 0 ≤ σ := ha.trans hσ.1
      positivity

/-- per-point tail bound of the scale measure -/
lemma tail (p ρ r y : ℝ) (hp : 0 < p) (hρ : 1 < ρ) (hρr : ρ < r) (hy : 0 ≤ y) :
    (∫⁻ σ in Icc (Real.log ρ) (Real.log r),
        ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (p * (if p ≤ Real.exp σ * y then 1 else 0)))
      + ENNReal.ofReal (1 / r) * ENNReal.ofReal (p * (if p ≤ r * y then 1 else 0))
      ≤ ENNReal.ofReal y := by
  have hr0 : 0 < r := by linarith
  by_cases hry : p ≤ r * y
  · have hy0 : 0 < y := by
      by_contra h; push Not at h
      have : y = 0 := le_antisymm h hy
      rw [this] at hry; linarith
    set L := Real.log (p / y) with hL
    have hLr : L ≤ Real.log r := by
      rw [hL]; exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ hy0]; linarith)
    have hbound : ∀ σ ∈ Icc (Real.log ρ) (Real.log r),
        ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (p * (if p ≤ Real.exp σ * y then 1 else 0))
          ≤ (Icc L (Real.log r)).indicator (fun σ => ENNReal.ofReal (p * Real.exp (-σ))) σ := by
      intro σ hσ
      by_cases hs : p ≤ Real.exp σ * y
      · have hLs : L ≤ σ := by
          rw [hL, Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hy0]
          exact hs
        rw [indicator_of_mem (show σ ∈ Icc L (Real.log r) from ⟨hLs, hσ.2⟩), if_pos hs, mul_one,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      · rw [if_neg hs, mul_zero, ENNReal.ofReal_zero, mul_zero]
        positivity
    have h1 := setLIntegral_mono (μ := volume) (s := Icc (Real.log ρ) (Real.log r))
      ((measurable_const.mul (by fun_prop : Measurable fun σ : ℝ => Real.exp (-σ))).ennreal_ofReal
        |>.indicator measurableSet_Icc) hbound
    have h2 : ∫⁻ σ in Icc (Real.log ρ) (Real.log r),
        (Icc L (Real.log r)).indicator (fun σ => ENNReal.ofReal (p * Real.exp (-σ))) σ
        ≤ ENNReal.ofReal (p * (Real.exp (-L) - Real.exp (-Real.log r))) := by
      refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
      rw [lintegral_indicator measurableSet_Icc, lint_exp_neg L (Real.log r) p hLr hp.le]
    have he1 : Real.exp (-L) = y / p := by
      rw [hL, Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have he2 : Real.exp (-Real.log r) = 1 / r := by
      rw [Real.exp_neg, Real.exp_log hr0, one_div]
    rw [he1, he2] at h2
    rw [if_pos hry, mul_one]
    calc _ ≤ ENNReal.ofReal (p * (y / p - 1 / r)) + ENNReal.ofReal (1 / r) * ENNReal.ofReal p :=
          add_le_add_left (h1.trans h2) _
      _ = ENNReal.ofReal y := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add]
        · congr 1; field_simp; ring
        · have : p / r ≤ y := by rw [div_le_iff₀ hr0]; linarith
          have : p * (y / p - 1 / r) = y - p / r := by field_simp
          rw [this]; linarith
        · positivity
  · push Not at hry
    have hzero : ∀ σ ∈ Icc (Real.log ρ) (Real.log r),
        ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (p * (if p ≤ Real.exp σ * y then 1 else 0))
          = 0 := by
      intro σ hσ
      have : Real.exp σ ≤ r := by
        calc Real.exp σ ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr hσ.2
          _ = r := Real.exp_log hr0
      have : Real.exp σ * y < p := lt_of_le_of_lt (mul_le_mul_of_nonneg_right this hy) hry
      rw [if_neg (not_le.mpr this)]; simp
    rw [setLIntegral_congr_fun measurableSet_Icc hzero, lintegral_zero, if_neg (not_le.mpr hry)]
    simp

end MSC

namespace MSC

lemma ind_eq (p : ℝ) (c : Prop) [Decidable c] :
    ENNReal.ofReal (p * (if c then 1 else 0)) = if c then ENNReal.ofReal p else 0 := by
  split_ifs <;> simp

lemma I_finite (Φ : ℝ → ℝ) (hmono : Monotone Φ) (hnn : ∀ x, 0 ≤ Φ x)
    (hgrow : ∀ x d, 0 ≤ d → Real.exp d * Φ x ≤ Φ (x + d)) (p ρ : ℝ) (hρ : 0 < ρ)
    (hhigh : ∃ x, p ≤ ρ * Φ x) :
    ∫⁻ x, ENNReal.ofReal (Φ x * (if ρ * Φ x < p then 1 else 0)) < ⊤ := by
  obtain ⟨x0, hx0⟩ := hhigh
  have hpt : ∀ x, ENNReal.ofReal (Φ x * (if ρ * Φ x < p then 1 else 0))
      ≤ ENNReal.ofReal ((Iic x0).indicator (fun x => Φ x0 * Real.exp (-x0) * Real.exp x) x) := by
    intro x
    split_ifs with h
    · have hx : x ≤ x0 := by
        by_contra hc; push Not at hc
        have := hmono hc.le
        have : ρ * Φ x0 ≤ ρ * Φ x := mul_le_mul_of_nonneg_left this hρ.le
        linarith
      rw [indicator_of_mem (show x ∈ Iic x0 from hx)]
      apply ENNReal.ofReal_le_ofReal
      have hg := hgrow x (x0 - x) (by linarith)
      have : x + (x0 - x) = x0 := by ring
      rw [this] at hg
      have he : Real.exp (x0 - x) * Real.exp (-x0) * Real.exp x = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, show x0 - x + -x0 + x = 0 by ring, Real.exp_zero]
      have hpos : 0 < Real.exp (-x0) * Real.exp x := by positivity
      calc Φ x * 1 = Real.exp (x0 - x) * Φ x * (Real.exp (-x0) * Real.exp x) := by
            rw [show Real.exp (x0 - x) * Φ x * (Real.exp (-x0) * Real.exp x)
              = Φ x * (Real.exp (x0 - x) * Real.exp (-x0) * Real.exp x) by ring, he]
        _ ≤ Φ x0 * (Real.exp (-x0) * Real.exp x) := mul_le_mul_of_nonneg_right hg hpos.le
        _ = _ := by ring
    · simp
  have hio : IntegrableOn (fun x => Φ x0 * Real.exp (-x0) * Real.exp x) (Iic x0) :=
    (integrableOn_exp_Iic x0).const_mul _
  have hint : Integrable (fun x => (Iic x0).indicator (fun x => Φ x0 * Real.exp (-x0) * Real.exp x) x) :=
    hio.integrable_indicator measurableSet_Iic
  exact lt_of_le_of_lt (lintegral_mono hpt) hint.lintegral_lt_top

end MSC

open MSC

theorem solution (Φ : ℝ → ℝ) (hmono : Monotone Φ) (hnn : ∀ x, 0 ≤ Φ x)
    (hgrow : ∀ x d, 0 ≤ d → Real.exp d * Φ x ≤ Φ (x + d))
    (p ρ r : ℝ) (hp : 0 < p) (hρ : 1 < ρ) (hρr : ρ < r) (hhigh : ∃ x, p ≤ ρ * Φ x) :
    ENNReal.ofReal (p * ((1 + Real.log ρ) / ρ - 1 / r)) ≤
      (∫⁻ σ in Icc (Real.log ρ) (Real.log r), ENNReal.ofReal (Real.exp (-σ)) *
          ∫⁻ x, ENNReal.ofReal (p * (if Real.exp σ * Φ x < p then 1 else 0)
            - max (p - ρ * Φ (x + σ)) 0))
        + ENNReal.ofReal (1 / r) *
          ∫⁻ x, ENNReal.ofReal (p * (if Real.exp (Real.log r) * Φ x < p then 1 else 0)
            - max (p - ρ * Φ (x + Real.log r)) 0) := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  set lρ := Real.log ρ with hlρ
  set lr := Real.log r with hlr
  have hlρ0 : 0 < lρ := Real.log_pos hρ
  have hle : lρ ≤ lr := Real.log_le_log hρ0 hρr.le
  have hΦm : Measurable Φ := hmono.measurable
  -- hlow
  have hne : ∃ x, ρ * Φ x < p := by
    set d := ρ * Φ 0 / p with hd
    have hd0 : 0 ≤ d := by have := hnn 0; positivity
    refine ⟨0 - d, ?_⟩
    have hg := hgrow (0 - d) d hd0
    rw [show 0 - d + d = 0 by ring] at hg
    have hed : d < Real.exp d := by linarith [Real.add_one_le_exp d]
    have hpos := hnn (0 - d)
    by_contra hc; push Not at hc
    have h1 : p * Real.exp d ≤ ρ * (Real.exp d * Φ (0 - d)) := by nlinarith [Real.exp_pos d]
    have h2 : ρ * (Real.exp d * Φ (0 - d)) ≤ ρ * Φ 0 := mul_le_mul_of_nonneg_left hg hρ0.le
    have h3 : ρ * Φ 0 = d * p := by rw [hd]; field_simp
    nlinarith
  set I := ∫⁻ x, ENNReal.ofReal (Φ x * (if ρ * Φ x < p then 1 else 0)) with hI
  set Yf : ℝ → ℝ → ENNReal := fun σ x =>
    ENNReal.ofReal (p * (if p ≤ Real.exp σ * Φ x ∧ ρ * Φ x < p then 1 else 0)) with hYf
  have hYm : Measurable (Function.uncurry Yf) := by
    have hs : MeasurableSet {q : ℝ × ℝ | p ≤ Real.exp q.1 * Φ q.2 ∧ ρ * Φ q.2 < p} :=
      (measurableSet_le measurable_const
          ((Real.measurable_exp.comp measurable_fst).mul (hΦm.comp measurable_snd))).inter
        (measurableSet_lt (measurable_const.mul (hΦm.comp measurable_snd)) measurable_const)
    refine (measurable_const.mul (Measurable.ite hs measurable_const measurable_const)).ennreal_ofReal
  have hYm1 : ∀ σ, Measurable (Yf σ) := fun σ => hYm.comp (measurable_const.prodMk measurable_id)
  -- step 1: per-scale identity
  have step1 : ∀ σ, ρ ≤ Real.exp σ → 0 ≤ σ →
      (∫⁻ x, ENNReal.ofReal (p * (if Real.exp σ * Φ x < p then 1 else 0) - max (p - ρ * Φ (x + σ)) 0))
        + ∫⁻ x, Yf σ x = ENNReal.ofReal (p * σ) + ENNReal.ofReal ρ * I := by
    intro σ hσ hσ0
    have hadd := lintegral_add_right (μ := (volume : Measure ℝ)) (fun x => ENNReal.ofReal
      (p * (if Real.exp σ * Φ x < p then 1 else 0) - max (p - ρ * Φ (x + σ)) 0)) (hYm1 σ)
    rw [← hadd]
    have hpt : ∀ x, ENNReal.ofReal (p * (if Real.exp σ * Φ x < p then 1 else 0)
          - max (p - ρ * Φ (x + σ)) 0) + Yf σ x
        = ({x | ρ * Φ x < p ∧ p ≤ ρ * Φ (x + σ)}.indicator (fun _ => ENNReal.ofReal p) x)
          + ENNReal.ofReal (ρ * Φ (x + σ) * (if ρ * Φ (x + σ) < p then 1 else 0)) := by
      intro x
      obtain ⟨hg0, hid⟩ := identity Φ p ρ hnn hgrow hρ hp σ hσ hσ0 x
      unfold g at hg0 hid
      simp only [hYf]
      rw [← ENNReal.ofReal_add hg0 (by positivity), hid,
        ENNReal.ofReal_add (by split_ifs <;> simp [hp.le])
          (mul_nonneg (mul_nonneg hρ0.le (hnn _)) (by split_ifs <;> norm_num)), ind_eq]
      congr 1
      by_cases hc : ρ * Φ x < p ∧ p ≤ ρ * Φ (x + σ)
      · rw [if_pos hc, indicator_of_mem (show x ∈ {x | ρ * Φ x < p ∧ p ≤ ρ * Φ (x + σ)} from hc)]
      · rw [if_neg hc, indicator_of_notMem (show x ∉ {x | ρ * Φ x < p ∧ p ≤ ρ * Φ (x + σ)} from hc)]
    simp_rw [hpt]
    have hsm : MeasurableSet {x : ℝ | ρ * Φ x < p ∧ p ≤ ρ * Φ (x + σ)} :=
      (measurableSet_lt (measurable_const.mul hΦm) measurable_const).inter
        (measurableSet_le measurable_const
          (measurable_const.mul (hΦm.comp (measurable_id.add_const σ))))
    rw [lintegral_add_left ((measurable_const.indicator hsm))]
    rw [lintegral_indicator_const hsm, half_line Φ p ρ hmono hρ0 hne hhigh σ hσ0]
    have htr := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x => ENNReal.ofReal (ρ * Φ x * (if ρ * Φ x < p then 1 else 0))) σ
    rw [htr]
    have hm : ∀ x, ENNReal.ofReal (ρ * Φ x * (if ρ * Φ x < p then 1 else 0))
        = ENNReal.ofReal ρ * ENNReal.ofReal (Φ x * (if ρ * Φ x < p then 1 else 0)) := by
      intro x; rw [← ENNReal.ofReal_mul hρ0.le]; ring_nf
    simp_rw [hm]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hp.le]
  -- notation
  set X : ℝ → ENNReal := fun σ => ∫⁻ x, ENNReal.ofReal (p * (if Real.exp σ * Φ x < p then 1 else 0)
      - max (p - ρ * Φ (x + σ)) 0) with hX
  set Yi : ℝ → ENNReal := fun σ => ∫⁻ x, Yf σ x with hYi
  have hYim : Measurable Yi := hYm.lintegral_prod_right'
  have hem : Measurable (fun σ : ℝ => ENNReal.ofReal (Real.exp (-σ))) := by fun_prop
  have heρ : Real.exp (-lρ) = 1 / ρ := by rw [Real.exp_neg, Real.exp_log hρ0, one_div]
  have her : Real.exp (-lr) = 1 / r := by rw [Real.exp_neg, Real.exp_log hr0, one_div]
  have hexplr : Real.exp lr = r := Real.exp_log hr0
  -- step 3: total identity (as an inequality)
  have hXY : ∀ σ ∈ Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * X σ + ENNReal.ofReal (Real.exp (-σ)) * Yi σ
      = ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (p * σ)
        + ENNReal.ofReal (Real.exp (-σ)) * (ENNReal.ofReal ρ * I) := by
    intro σ hσ
    have hρσ : ρ ≤ Real.exp σ := by
      calc ρ = Real.exp lρ := (Real.exp_log hρ0).symm
        _ ≤ Real.exp σ := Real.exp_le_exp.mpr hσ.1
    rw [← mul_add, ← mul_add, step1 σ hρσ (hlρ0.le.trans hσ.1)]
  have htot1 : (∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * X σ)
      + ∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * Yi σ
      = ENNReal.ofReal (p * ((lρ + 1) * Real.exp (-lρ) - (lr + 1) * Real.exp (-lr)))
        + ENNReal.ofReal (Real.exp (-lρ) - Real.exp (-lr)) * (ENNReal.ofReal ρ * I) := by
    have hadd := lintegral_add_right (μ := (volume : Measure ℝ).restrict (Icc lρ lr))
      (fun σ => ENNReal.ofReal (Real.exp (-σ)) * X σ)
      (show Measurable (fun σ => ENNReal.ofReal (Real.exp (-σ)) * Yi σ) from hem.mul hYim)
    have hadd2 := lintegral_add_left (μ := (volume : Measure ℝ).restrict (Icc lρ lr))
      (show Measurable (fun σ : ℝ => ENNReal.ofReal (Real.exp (-σ)) * ENNReal.ofReal (p * σ))
        by fun_prop)
      (fun σ => ENNReal.ofReal (Real.exp (-σ)) * (ENNReal.ofReal ρ * I))
    rw [← hadd, setLIntegral_congr_fun measurableSet_Icc hXY, hadd2, lintegral_mul_const _ hem,
      lint_mul_exp_neg lρ lr p hle hlρ0.le hp.le]
    congr 2
    simpa using lint_exp_neg lρ lr 1 hle zero_le_one
  have hρlr : ρ ≤ Real.exp lr := by rw [hexplr]; exact hρr.le
  have htot2 := step1 lr hρlr (hlρ0.le.trans hle)
  -- step 4: Y ≤ I
  have hY : (∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * Yi σ)
      + ENNReal.ofReal (1 / r) * Yi lr ≤ I := by
    have hswap : (∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * Yi σ)
        = ∫⁻ x, ∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * Yf σ x := by
      have h1 : ∀ σ, ENNReal.ofReal (Real.exp (-σ)) * Yi σ
          = ∫⁻ x, ENNReal.ofReal (Real.exp (-σ)) * Yf σ x := fun σ =>
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      simp_rw [h1]
      refine lintegral_lintegral_swap ?_
      exact ((hem.comp measurable_fst).mul hYm).aemeasurable
    have hjm : Measurable (Function.uncurry fun (σ x : ℝ) =>
        ENNReal.ofReal (Real.exp (-σ)) * Yf σ x) := (hem.comp measurable_fst).mul hYm
    have hm2 : Measurable (fun x => ∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * Yf σ x) :=
      hjm.lintegral_prod_left'
    have hadd3 := lintegral_add_left (μ := (volume : Measure ℝ)) hm2 (fun x => ENNReal.ofReal (1 / r) * Yf lr x)
    rw [hswap, show ENNReal.ofReal (1 / r) * Yi lr = ∫⁻ x, ENNReal.ofReal (1 / r) * Yf lr x from
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm, ← hadd3]
    refine lintegral_mono fun x => ?_
    by_cases hx : ρ * Φ x < p
    · have hc : ∀ σ, Yf σ x = ENNReal.ofReal (p * (if p ≤ Real.exp σ * Φ x then 1 else 0)) := by
        intro σ
        simp only [hYf, hx, and_true]
      simp_rw [hc]
      rw [hexplr, if_pos hx, mul_one]
      exact tail p ρ r (Φ x) hp hρ hρr (hnn x)
    · have hc : ∀ σ, Yf σ x = 0 := by
        intro σ
        simp only [hYf, hx, and_false, if_false, mul_zero, ENNReal.ofReal_zero]
      simp_rw [hc]
      simp
  -- step 5
  have hIfin : I ≠ ⊤ := (I_finite Φ hmono hnn hgrow p ρ hρ0 hhigh).ne
  -- step 6
  have hsum : ENNReal.ofReal (p * ((1 + lρ) / ρ - 1 / r)) + I
      ≤ ((∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * X σ) + ENNReal.ofReal (1 / r) * X lr)
        + ((∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * Yi σ)
          + ENNReal.ofReal (1 / r) * Yi lr) := by
    have e1 : ((∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * X σ) + ENNReal.ofReal (1 / r) * X lr)
        + ((∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * Yi σ)
          + ENNReal.ofReal (1 / r) * Yi lr)
        = ((∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * X σ)
            + ∫⁻ σ in Icc lρ lr, ENNReal.ofReal (Real.exp (-σ)) * Yi σ)
          + ENNReal.ofReal (1 / r) * (X lr + Yi lr) := by ring
    rw [e1, htot1, htot2, heρ, her]
    -- RHS = ofReal(a) + ofReal(1/ρ - 1/r) * (ofReal ρ * I) + ofReal(1/r) * (ofReal(p lr) + ofReal ρ * I)
    have hI1 : ENNReal.ofReal (1 / ρ - 1 / r) * (ENNReal.ofReal ρ * I)
        + ENNReal.ofReal (1 / r) * (ENNReal.ofReal ρ * I) = I := by
      rw [← add_mul, ← ENNReal.ofReal_add (by
        have : 1 / r ≤ 1 / ρ := one_div_le_one_div_of_le hρ0 hρr.le
        linarith) (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by
          have : (1 / ρ - 1 / r + 1 / r) = 1 / ρ := by ring
          rw [this]; positivity)]
      have : (1 / ρ - 1 / r + 1 / r) * ρ = 1 := by field_simp; ring
      rw [this, ENNReal.ofReal_one, one_mul]
    have hP : ENNReal.ofReal (p * ((1 + lρ) / ρ - 1 / r))
        ≤ ENNReal.ofReal (p * ((lρ + 1) * (1 / ρ) - (lr + 1) * (1 / r)))
          + ENNReal.ofReal (1 / r) * ENNReal.ofReal (p * lr) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
      congr 1; field_simp; ring
    calc ENNReal.ofReal (p * ((1 + lρ) / ρ - 1 / r)) + I
        ≤ (ENNReal.ofReal (p * ((lρ + 1) * (1 / ρ) - (lr + 1) * (1 / r)))
          + ENNReal.ofReal (1 / r) * ENNReal.ofReal (p * lr))
          + (ENNReal.ofReal (1 / ρ - 1 / r) * (ENNReal.ofReal ρ * I)
            + ENNReal.ofReal (1 / r) * (ENNReal.ofReal ρ * I)) := by rw [hI1]; exact add_le_add hP le_rfl
      _ = _ := by ring
  have hfin := le_trans hsum (add_le_add le_rfl hY)
  exact ENNReal.le_of_add_le_add_right hIfin hfin
