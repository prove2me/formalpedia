-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_core_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:47:15.649687+00:00
-- url     : https://prove2.me/submissions/7778642c-ad54-4637-a64c-aef19a9bbe89

import Mathlib
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Real Set Finset

namespace CoreAux
open NatInvMeasMWU

noncomputable def S (a y : ℝ) : ℝ := 1 / (Real.exp (-a * y) + 1)
noncomputable def dd (a : ℝ) : ℝ := Real.sqrt (1 / 4 - 1 / a)

theorem Fconj_eq (a b y : ℝ) : Fconj a b y = y + b - S a y := rfl

theorem S_pos (a y : ℝ) : 0 < S a y := by unfold S; positivity

theorem S_lt_one (a y : ℝ) : S a y < 1 := by
  unfold S
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-a * y)]

theorem S_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (S a) := by
  intro y y' h
  unfold S
  apply one_div_lt_one_div_of_lt (by positivity)
  have : Real.exp (-a * y') < Real.exp (-a * y) := Real.exp_lt_exp.2 (by nlinarith)
  linarith

theorem hasDerivAt_S (a y : ℝ) : HasDerivAt (S a) (a * S a y * (1 - S a y)) y := by
  have hE : HasDerivAt (fun y => Real.exp (-a * y) + 1) (Real.exp (-a * y) * (-a)) y := by
    have := ((hasDerivAt_id y).const_mul (-a)).exp
    simpa using this.add_const 1
  have hne : Real.exp (-a * y) + 1 ≠ 0 := by positivity
  have h := hE.inv hne
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
  · simp [S]
  · simp only [S]
    field_simp
    ring

theorem hasDerivAt_F (a b y : ℝ) :
    HasDerivAt (Fconj a b) (1 - a * (S a y * (1 - S a y))) y := by
  have h : HasDerivAt (fun z => z + b - S a z) (1 - a * S a y * (1 - S a y)) y :=
    ((hasDerivAt_id' y).add_const b).sub (hasDerivAt_S a y)
  exact h.congr_deriv (by ring)

theorem dd_bounds (a : ℝ) (ha : 4 < a) : 0 < dd a ∧ dd a < 1 / 2 := by
  have h1 : 1 / a < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 < 1 / a := by positivity
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  rw [dd, Real.sqrt_lt' (by norm_num)]
  nlinarith

theorem dd_sq (a : ℝ) (ha : 4 < a) : dd a ^ 2 = 1 / 4 - 1 / a := by
  have h1 : 1 / a < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [dd, Real.sq_sqrt (by linarith)]

theorem dd_lower (a : ℝ) (ha : 55 / 2 ≤ a) : (4622 : ℝ) / 10000 ≤ dd a := by
  rw [dd]
  apply Real.le_sqrt_of_sq_le
  have : 1 / a ≤ 2 / 55 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  nlinarith

theorem yr_eq (a : ℝ) : yr a = (1 / a) * Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) := by
  simp only [yr, toY, critR, dd]
  congr 2
  ring

theorem yl_eq (a : ℝ) (ha : 4 < a) : yl a = - yr a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  rw [yr_eq]
  simp only [yl, toY, critL]
  rw [show (1 : ℝ) - (1 / 2 - Real.sqrt (1 / 4 - 1 / a)) = 1 / 2 + dd a by simp [dd]; ring]
  rw [show (1 / 2 - Real.sqrt (1 / 4 - 1 / a)) = 1 / 2 - dd a by simp [dd]]
  rw [show (1 / 2 - dd a) / (1 / 2 + dd a) = ((1 / 2 + dd a) / (1 / 2 - dd a))⁻¹ from
    (inv_div _ _).symm, Real.log_inv]
  ring

theorem S_yr (a : ℝ) (ha : 4 < a) : S a (yr a) = 1 / 2 + dd a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have ha0 : a ≠ 0 := by linarith
  have hR : 0 < (1 / 2 + dd a) / (1 / 2 - dd a) := div_pos (by linarith) (by linarith)
  have : -a * yr a = - Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) := by
    rw [yr_eq]; field_simp
  rw [S, this, Real.exp_neg, Real.exp_log hR]
  have hne : (1 / 2 - dd a) ≠ 0 := by linarith
  field_simp
  ring

theorem S_yl (a : ℝ) (ha : 4 < a) : S a (yl a) = 1 / 2 - dd a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have ha0 : a ≠ 0 := by linarith
  have hR : 0 < (1 / 2 + dd a) / (1 / 2 - dd a) := div_pos (by linarith) (by linarith)
  have : -a * yl a = Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) := by
    rw [yl_eq a ha, yr_eq]; field_simp
  rw [S, this, Real.exp_log hR]
  have hne : (1 / 2 - dd a) ≠ 0 := by linarith
  rw [div_add_one hne, one_div_div]
  have : (1 / 2 + dd a + (1 / 2 - dd a)) = 1 := by ring
  rw [this, div_one]

theorem S_yf (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) : S a (yf a b) = b := by
  have hr : 0 < b / (1 - b) := div_pos hb0 (by linarith)
  have : -a * yf a b = - Real.log (b / (1 - b)) := by
    simp only [yf, toY]; field_simp
  rw [S, this, Real.exp_neg, Real.exp_log hr]
  have : (1 - b) ≠ 0 := by linarith
  field_simp
  ring

theorem le_exp_of_taylor (r : ℝ) (m n : ℕ) (L1 L : ℝ) (hr0 : 0 ≤ r) (hL1 : 0 ≤ L1)
    (h1 : L1 ≤ ∑ i ∈ range n, r ^ i / (i.factorial : ℝ)) (h2 : L ≤ L1 ^ m) :
    L ≤ Real.exp (m * r) := by
  rw [Real.exp_nat_mul]
  exact h2.trans (pow_le_pow_left₀ hL1 (h1.trans (Real.sum_le_exp_of_nonneg hr0 n)) m)

theorem log_bound : Real.log (55 / 2) < 332 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := le_exp_of_taylor (83 / 100) 4 10 (2293 / 1000) (2751 / 100) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
  have e : ((4 : ℕ) : ℝ) * (83 / 100) = 332 / 100 := by norm_num
  rw [e] at h
  linarith

theorem yr_pos (a : ℝ) (ha : 4 < a) : 0 < yr a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  rw [yr_eq]
  apply mul_pos (by positivity)
  apply Real.log_pos
  rw [one_lt_div (by linarith)]
  linarith

theorem yr_upper (a : ℝ) (ha₁ : 55 / 2 ≤ a) : yr a < 1208 / 10000 := by
  have ha : 4 < a := by linarith
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hR : (1 / 2 + dd a) / (1 / 2 - dd a) < a := by
    rw [div_lt_iff₀ (by linarith)]
    have : (1 / 2 + dd a) * (1 / 2 - dd a) = 1 / a := by nlinarith
    have ha0 : 0 < a := by linarith
    have : a * (1 / 2 - dd a) * (1 / 2 + dd a) = 1 := by
      field_simp at this ⊢; nlinarith
    nlinarith
  have hpos : 0 < (1 / 2 + dd a) / (1 / 2 - dd a) := div_pos (by linarith) (by linarith)
  have hlog : Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) < Real.log a :=
    Real.log_lt_log hpos hR
  have hla : Real.log a ≤ Real.log (55 / 2) + (a / (55 / 2) - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < a / (55 / 2) by positivity)
    rw [Real.log_div (by linarith) (by norm_num)] at this
    linarith
  have hl := log_bound
  rw [yr_eq]
  have ha0 : 0 < a := by linarith
  rw [one_div_mul_eq_div, div_lt_iff₀ ha0]
  nlinarith

theorem yf_nonpos (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb : b ≤ 1 / 2) : yf a b ≤ 0 := by
  simp only [yf, toY]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply Real.log_nonpos (div_pos hb0 (by linarith)).le
  rw [div_le_one (by linarith)]; linarith

theorem yl_lt_yf (a b : ℝ) (ha : 4 < a) (hb : 1 / 4 ≤ b) (hb1 : b < 1) (hd : 1 / 4 < dd a) :
    yl a < yf a b := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  rw [yl_eq a ha, yr_eq]
  simp only [yf, toY]
  rw [← mul_neg, ← Real.log_inv, inv_div]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply Real.log_lt_log (div_pos (by linarith) (by linarith))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `S(1-S) < 1/a` outside `[y_l, y_r]`, `> 1/a` inside. -/
theorem D1_pos_left (a y : ℝ) (ha : 4 < a) (hy : y < yl a) :
    0 < 1 - a * (S a y * (1 - S a y)) := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hS : S a y < 1 / 2 - dd a := by
    rw [← S_yl a ha]; exact S_strictMono (by linarith) hy
  have hS0 := S_pos a y
  have : S a y * (1 - S a y) < 1 / a := by nlinarith
  have ha0 : 0 < a := by linarith
  have := mul_lt_mul_of_pos_left this ha0
  rw [mul_one_div_cancel ha0.ne'] at this
  linarith

theorem D1_pos_right (a y : ℝ) (ha : 4 < a) (hy : yr a < y) :
    0 < 1 - a * (S a y * (1 - S a y)) := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hS : 1 / 2 + dd a < S a y := by
    rw [← S_yr a ha]; exact S_strictMono (by linarith) hy
  have hS1 := S_lt_one a y
  have : S a y * (1 - S a y) < 1 / a := by nlinarith
  have ha0 : 0 < a := by linarith
  have := mul_lt_mul_of_pos_left this ha0
  rw [mul_one_div_cancel ha0.ne'] at this
  linarith

theorem D1_neg_mid (a y : ℝ) (ha : 4 < a) (hy1 : yl a < y) (hy2 : y < yr a) :
    1 - a * (S a y * (1 - S a y)) < 0 := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hS1 : 1 / 2 - dd a < S a y := by
    rw [← S_yl a ha]; exact S_strictMono (by linarith) hy1
  have hS2 : S a y < 1 / 2 + dd a := by
    rw [← S_yr a ha]; exact S_strictMono (by linarith) hy2
  have : 1 / a < S a y * (1 - S a y) := by nlinarith
  have ha0 : 0 < a := by linarith
  have := mul_lt_mul_of_pos_left this ha0
  rw [mul_one_div_cancel ha0.ne'] at this
  linarith

theorem F_cont (a b : ℝ) : Continuous (Fconj a b) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_F a b y).continuousAt

theorem F_mono_left (a b : ℝ) (ha : 4 < a) : StrictMonoOn (Fconj a b) (Iic (yl a)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) (F_cont a b).continuousOn
  intro x hx
  rw [interior_Iic] at hx
  rw [(hasDerivAt_F a b x).deriv]
  exact D1_pos_left a x ha hx

theorem F_mono_right (a b : ℝ) (ha : 4 < a) : StrictMonoOn (Fconj a b) (Ici (yr a)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (F_cont a b).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_F a b x).deriv]
  exact D1_pos_right a x ha hx

theorem F_anti_mid (a b : ℝ) (ha : 4 < a) : StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (F_cont a b).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_F a b x).deriv]
  exact D1_neg_mid a x ha hx.1 hx.2

end CoreAux

open CoreAux NatInvMeasMWU in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a) :
    yl a = - yr a ∧ 0 < yr a ∧
    Fconj a b (yr a) < Fconj a b (Fconj a b (yl a)) ∧
    Fconj a b (Fconj a b (yl a)) < yl a ∧ yl a < yf a b ∧ yf a b ≤ 0 ∧
    yr a < Fconj a b (yl a) ∧ Fconj a b (yf a b) = yf a b ∧
    StrictMonoOn (Fconj a b) (Iic (yl a)) ∧ StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)) ∧
    StrictMonoOn (Fconj a b) (Ici (yr a)) ∧
    MapsTo (Fconj a b) (Icc (Fconj a b (yr a)) (Fconj a b (yl a)))
      (Icc (Fconj a b (yr a)) (Fconj a b (yl a))) := by
  have ha : 4 < a := by linarith
  obtain ⟨hd0, hd1⟩ := dd_bounds a ha
  have hdl := dd_lower a ha₁
  have hyu := yr_upper a ha₁
  have hyp := yr_pos a ha
  have hyl := yl_eq a ha
  have hp0 : Fconj a b (yr a) = yr a + b - (1 / 2 + dd a) := by rw [Fconj_eq, S_yr a ha]
  have hp5 : Fconj a b (yl a) = - yr a + b - (1 / 2 - dd a) := by rw [Fconj_eq, S_yl a ha, hyl]
  -- h₂ : F (p0) = yl
  have h2' : Fconj a b (Fconj a b (yr a)) = yl a := h₂
  have hb_lo : (1 / 2 + dd a - 2 * yr a) / 2 ≤ b := by
    have := S_pos a (Fconj a b (yr a))
    rw [Fconj_eq, hp0, hyl] at h2'
    rw [hp0] at this
    linarith
  set p0 := Fconj a b (yr a) with hp0def
  set p5 := Fconj a b (yl a) with hp5def
  have hp5r : yr a < p5 := by rw [hp5]; nlinarith
  have hp0l : p0 < yl a := by rw [hp0, hyl]; nlinarith
  have hSp5 : 1 / 2 + dd a < S a p5 := by rw [← S_yr a ha]; exact S_strictMono (by linarith) hp5r
  have hSp5' := S_lt_one a p5
  have hp1 : Fconj a b p5 = p5 + b - S a p5 := Fconj_eq _ _ _
  have hp1l : Fconj a b p5 < yl a := by rw [hp1, hyl]; linarith [hp5]
  have hp01 : p0 < Fconj a b p5 := by rw [hp1]; linarith [hp5, hp0]
  have hylf : yl a < yf a b := yl_lt_yf a b ha hb₁ (by linarith) (by linarith)
  have hyf0 : yf a b ≤ 0 := yf_nonpos a b (by linarith) (by linarith) hb₂
  have hFf : Fconj a b (yf a b) = yf a b := by
    rw [Fconj_eq, S_yf a b (by linarith) (by linarith) (by linarith)]; ring
  have hm1 := F_mono_left a b ha
  have hm2 := F_anti_mid a b ha
  have hm3 := F_mono_right a b ha
  refine ⟨hyl, hyp, hp01, hp1l, hylf, hyf0, hp5r, hFf, hm1, hm2, hm3, ?_⟩
  -- invariance of the core
  intro x ⟨hx0, hx5⟩
  have hylr : yl a ≤ yr a := by linarith
  rcases le_or_gt x (yl a) with h1 | h1
  · -- x ∈ [p0, yl]
    have e1 : Fconj a b p0 ≤ Fconj a b x :=
      hm1.monotoneOn (show p0 ∈ Iic (yl a) from hp0l.le) h1 hx0
    have e2 : Fconj a b x ≤ p5 := hm1.monotoneOn h1 (le_refl (yl a)) h1
    rw [h2'] at e1
    exact ⟨by linarith, e2⟩
  rcases le_or_gt x (yr a) with h2 | h2
  · have e1 : Fconj a b x ≤ p5 :=
      hm2.antitoneOn ⟨le_refl _, hylr⟩ ⟨h1.le, h2⟩ h1.le
    have e2 : p0 ≤ Fconj a b x :=
      hm2.antitoneOn ⟨h1.le, h2⟩ ⟨hylr, le_refl _⟩ h2
    exact ⟨e2, e1⟩
  · have e1 : p0 ≤ Fconj a b x := hm3.monotoneOn (le_refl (yr a)) (show yr a ≤ x from h2.le) h2.le
    have e2 : Fconj a b x ≤ Fconj a b p5 :=
      hm3.monotoneOn (show yr a ≤ x from h2.le) (show yr a ≤ p5 from hp5r.le) hx5
    exact ⟨e1, by linarith⟩
