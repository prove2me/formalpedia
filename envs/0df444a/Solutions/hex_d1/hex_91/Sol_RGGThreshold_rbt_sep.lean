-- Prove2me | solution 1 for RGGThreshold.rbt_sep
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:43:13.032175+00:00
-- url     : https://prove2.me/submissions/a7ac5949-dfde-4646-8877-76d36144e9aa

import Mathlib

open MeasureTheory

namespace RBTSep

lemma exp_neg_le (y : ℝ) (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 1 - x ≤ Real.exp (-x) := by
    intro x _; have := Real.add_one_le_exp (-x); linarith
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x))
      (-1 + x + Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x :=
      (hasDerivAt_neg x).exp.congr_deriv (by ring)
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hg : MonotoneOn (fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Continuous.continuousOn (by fun_prop))
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]; have := h1 x (le_of_lt hx); linarith
  have := hg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  simp at this; linarith

end RBTSep

open RBTSep in
theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (B Ymax K : ℝ)
    (hXb : ∀ ω, |X ω| ≤ B) (hY0 : ∀ ω, 0 ≤ Y ω) (hYb : ∀ ω, Y ω ≤ Ymax)
    (hK : ∫ ω, Real.exp (2 * (X ω - ∫ ω', X ω' ∂μ)) ∂μ ≤ K) :
    ∫ ω, Real.exp (X ω - Y ω) ∂μ ≤
      (∫ ω, Real.exp (X ω) ∂μ) * Real.exp (-(∫ ω, Y ω ∂μ) +
        Real.sqrt K * Real.sqrt (∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ) + Ymax ^ 2) := by
  set EX := ∫ ω, X ω ∂μ with hEX
  set EY := ∫ ω, Y ω ∂μ with hEY
  set V := ∫ ω, (Y ω - EY) ^ 2 ∂μ with hV
  -- bounded integrability helper
  have bint : ∀ f : Ω → ℝ, Measurable f → ∀ c : ℝ, (∀ ω, |f ω| ≤ c) → Integrable f μ := by
    intro f hf c hc
    exact (integrable_const c).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hc ω)
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 : μ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  have hYmax0 : 0 ≤ Ymax := le_trans (hY0 (Classical.arbitrary _)) (hYb _)
  have hYabs : ∀ ω, |Y ω| ≤ Ymax := fun ω => by rw [abs_of_nonneg (hY0 ω)]; exact hYb ω
  have hXi : Integrable X μ := bint X hX B hXb
  have hYi : Integrable Y μ := bint Y hY Ymax hYabs
  have hEXb : |EX| ≤ B := by
    have := abs_integral_le_integral_abs (f := X) (μ := μ)
    have h2 : ∫ ω, |X ω| ∂μ ≤ ∫ _ω, B ∂μ :=
      integral_mono hXi.abs (integrable_const B) hXb
    simp at h2; exact le_trans this h2
  -- w = exp (X - EX)
  set w : Ω → ℝ := fun ω => Real.exp (X ω - EX) with hw
  have hwm : Measurable w := (hX.sub_const EX).exp
  have hwb : ∀ ω, |w ω| ≤ Real.exp (2 * B) := by
    intro ω; rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have := hXb ω; have := abs_le.mp this; have := abs_le.mp hEXb; linarith [this]
  have hwi : Integrable w μ := bint w hwm _ hwb
  set Wt := ∫ ω, w ω ∂μ with hWt
  have hW1 : 1 ≤ Wt := by
    have h1 : ∀ ω, 1 + (X ω - EX) ≤ w ω := fun ω => by
      have := Real.add_one_le_exp (X ω - EX); simp only [hw]; linarith
    have i1 : Integrable (fun ω => X ω - EX) μ := hXi.sub (integrable_const EX)
    have i2 : Integrable (fun ω => 1 + (X ω - EX)) μ := (integrable_const 1).add i1
    have := integral_mono i2 hwi h1
    have e : ∫ ω, (1 + (X ω - EX)) ∂μ = 1 := by
      rw [integral_add (integrable_const 1) i1, integral_sub hXi (integrable_const EX)]
      simp [hEX]
    linarith
  -- K bound: ∫ w^2 ≤ K
  have hw2 : ∫ ω, w ω ^ 2 ∂μ ≤ K := by
    have : ∀ ω, w ω ^ 2 = Real.exp (2 * (X ω - EX)) := fun ω => by
      simp only [hw]; rw [← Real.exp_nat_mul]; ring_nf
    simp_rw [this]; exact hK
  have hK0 : 0 ≤ K := le_trans (integral_nonneg fun ω => sq_nonneg (w ω)) hw2
  -- integrability of products
  have hYc : ∀ ω, |Y ω - EY| ≤ 2 * Ymax := by
    intro ω
    have hEYb : |EY| ≤ Ymax := by
      have := abs_integral_le_integral_abs (f := Y) (μ := μ)
      have h2 : ∫ ω, |Y ω| ∂μ ≤ ∫ _ω, Ymax ∂μ :=
        integral_mono hYi.abs (integrable_const Ymax) hYabs
      simp at h2; exact le_trans this h2
    calc |Y ω - EY| ≤ |Y ω| + |EY| := abs_sub _ _
      _ ≤ 2 * Ymax := by linarith [hYabs ω]
  have prod_int : ∀ f g : Ω → ℝ, Measurable f → Measurable g → ∀ a b : ℝ,
      (∀ ω, |f ω| ≤ a) → (∀ ω, |g ω| ≤ b) → Integrable (fun ω => f ω * g ω) μ := by
    intro f g hf hg a b ha hb
    apply bint (fun ω => f ω * g ω) (hf.mul hg) (a * b)
    intro ω; show |f ω * g ω| ≤ a * b; rw [abs_mul]
    exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) (le_trans (abs_nonneg _) (ha ω))
  -- Step 1: ∫ w e^{-Y} ≤ ∫ w (1 - Y + Y^2/2)
  have hstep1 : ∫ ω, w ω * Real.exp (-Y ω) ∂μ ≤
      ∫ ω, w ω * (1 - Y ω + Y ω ^ 2 / 2) ∂μ := by
    apply integral_mono
    · exact prod_int _ _ hwm hY.neg.exp _ 1 hwb (fun ω => by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith [hY0 ω]))
    · exact prod_int _ _ hwm (by fun_prop) _ (1 + Ymax + Ymax ^ 2 / 2) hwb (fun ω => by
        have h0 := hY0 ω; have h1 := hYb ω
        rw [abs_le]; constructor <;> nlinarith)
    · intro ω
      exact mul_le_mul_of_nonneg_left (exp_neg_le _ (hY0 ω)) (le_of_lt (Real.exp_pos _))
  -- Step 2: split
  have hsplit : ∫ ω, w ω * (1 - Y ω + Y ω ^ 2 / 2) ∂μ =
      Wt - ∫ ω, w ω * Y ω ∂μ + (∫ ω, w ω * Y ω ^ 2 ∂μ) / 2 := by
    have e1 : ∀ ω, w ω * (1 - Y ω + Y ω ^ 2 / 2) = w ω - w ω * Y ω + (w ω * Y ω ^ 2) / 2 :=
      fun ω => by ring
    simp_rw [e1]
    have i1 : Integrable (fun ω => w ω * Y ω) μ := prod_int _ _ hwm hY _ _ hwb hYabs
    have i2 : Integrable (fun ω => w ω * Y ω ^ 2) μ :=
      prod_int _ _ hwm (hY.pow_const 2) _ (Ymax ^ 2) hwb (fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hYabs ω) 2)
    have j1 : Integrable (fun ω => w ω - w ω * Y ω) μ := hwi.sub i1
    have j2 : Integrable (fun ω => w ω * Y ω ^ 2 / 2) μ := i2.div_const 2
    rw [integral_add j1 j2, integral_sub hwi i1, integral_div]
  -- Y^2 term
  have hY2 : ∫ ω, w ω * Y ω ^ 2 ∂μ ≤ Wt * Ymax ^ 2 := by
    have : ∫ ω, w ω * Y ω ^ 2 ∂μ ≤ ∫ ω, w ω * Ymax ^ 2 ∂μ := by
      apply integral_mono
      · exact prod_int _ _ hwm (hY.pow_const 2) _ (Ymax ^ 2) hwb (fun ω => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hYabs ω) 2)
      · exact hwi.mul_const _
      · intro ω
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hY0 ω) (hYb ω) 2)
          (le_of_lt (Real.exp_pos _))
    rw [integral_mul_const] at this; exact this
  -- covariance identity: ∫ w Y = Wt EY + ∫ (w - Wt)(Y - EY)
  have hcov : ∫ ω, w ω * Y ω ∂μ = Wt * EY + ∫ ω, (w ω - Wt) * (Y ω - EY) ∂μ := by
    have e : ∀ ω, (w ω - Wt) * (Y ω - EY) = w ω * Y ω - EY * w ω - Wt * Y ω + Wt * EY :=
      fun ω => by ring
    simp_rw [e]
    have i1 : Integrable (fun ω => w ω * Y ω) μ := prod_int _ _ hwm hY _ _ hwb hYabs
    have j0 : Integrable (fun ω => EY * w ω) μ := hwi.const_mul EY
    have j0' : Integrable (fun ω => Wt * Y ω) μ := hYi.const_mul Wt
    have j1 : Integrable (fun ω => w ω * Y ω - EY * w ω) μ := i1.sub j0
    have j2 : Integrable (fun ω => w ω * Y ω - EY * w ω - Wt * Y ω) μ := j1.sub j0'
    rw [integral_add j2 (integrable_const _), integral_sub j1 j0', integral_sub i1 j0,
      integral_const_mul, integral_const_mul]
    simp [hWt, hEY]; ring
  -- Cauchy–Schwarz via AM-GM
  have hcs : -(Real.sqrt K * Real.sqrt V) ≤ ∫ ω, (w ω - Wt) * (Y ω - EY) ∂μ := by
    have hwc : ∀ ω, |w ω - Wt| ≤ 2 * Real.exp (2 * B) := by
      intro ω
      have hWb : |Wt| ≤ Real.exp (2 * B) := by
        have := abs_integral_le_integral_abs (f := w) (μ := μ)
        have h2 : ∫ ω, |w ω| ∂μ ≤ ∫ _ω, Real.exp (2 * B) ∂μ :=
          integral_mono hwi.abs (integrable_const _) hwb
        simp at h2; exact le_trans this h2
      calc |w ω - Wt| ≤ |w ω| + |Wt| := abs_sub _ _
        _ ≤ 2 * Real.exp (2 * B) := by linarith [hwb ω]
    have iP : Integrable (fun ω => (w ω - Wt) * (Y ω - EY)) μ :=
      prod_int _ _ (hwm.sub_const _) (hY.sub_const _) _ _ hwc hYc
    have iA : Integrable (fun ω => (w ω - Wt) ^ 2) μ :=
      bint _ ((hwm.sub_const _).pow_const 2) ((2 * Real.exp (2 * B)) ^ 2) (fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hwc ω) 2)
    have iB : Integrable (fun ω => (Y ω - EY) ^ 2) μ :=
      bint _ ((hY.sub_const _).pow_const 2) ((2 * Ymax) ^ 2) (fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hYc ω) 2)
    -- ∫ (w - Wt)^2 ≤ K
    have hA : ∫ ω, (w ω - Wt) ^ 2 ∂μ ≤ K := by
      have e : ∀ ω, (w ω - Wt) ^ 2 = w ω ^ 2 - 2 * Wt * w ω + Wt ^ 2 := fun ω => by ring
      have iw2 : Integrable (fun ω => w ω ^ 2) μ :=
        bint _ (hwm.pow_const 2) ((Real.exp (2 * B)) ^ 2) (fun ω => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hwb ω) 2)
      simp_rw [e]
      have j0 : Integrable (fun ω => 2 * Wt * w ω) μ := hwi.const_mul _
      have j1 : Integrable (fun ω => w ω ^ 2 - 2 * Wt * w ω) μ := iw2.sub j0
      rw [integral_add j1 (integrable_const _), integral_sub iw2 j0, integral_const_mul]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      nlinarith [hw2, sq_nonneg Wt]
    have key : ∀ s : ℝ, 0 < s →
        -((s * K + V / s) / 2) ≤ ∫ ω, (w ω - Wt) * (Y ω - EY) ∂μ := by
      intro s hs
      have pw : ∀ ω, -((s * (w ω - Wt) ^ 2 + (Y ω - EY) ^ 2 / s) / 2) ≤
          (w ω - Wt) * (Y ω - EY) := by
        intro ω
        have : 0 ≤ (s * (w ω - Wt) + (Y ω - EY)) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
        have e : (s * (w ω - Wt) + (Y ω - EY)) ^ 2 / s =
            s * (w ω - Wt) ^ 2 + (Y ω - EY) ^ 2 / s + 2 * ((w ω - Wt) * (Y ω - EY)) := by
          field_simp; ring
        linarith
      have jA : Integrable (fun ω => s * (w ω - Wt) ^ 2) μ := iA.const_mul s
      have jB : Integrable (fun ω => (Y ω - EY) ^ 2 / s) μ := iB.div_const s
      have jC : Integrable (fun ω => s * (w ω - Wt) ^ 2 + (Y ω - EY) ^ 2 / s) μ := jA.add jB
      have jD : Integrable (fun ω => (s * (w ω - Wt) ^ 2 + (Y ω - EY) ^ 2 / s) / 2) μ :=
        jC.div_const 2
      have jE : Integrable (fun ω => -((s * (w ω - Wt) ^ 2 + (Y ω - EY) ^ 2 / s) / 2)) μ := jD.neg
      have := integral_mono jE iP pw
      rw [integral_neg, integral_div, integral_add jA jB,
        integral_const_mul, integral_div] at this
      have hsA : s * ∫ ω, (w ω - Wt) ^ 2 ∂μ ≤ s * K := mul_le_mul_of_nonneg_left hA hs.le
      linarith
    have hV0 : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
    rcases eq_or_lt_of_le hV0 with hV | hV
    · -- V = 0
      rw [← hV, Real.sqrt_zero, mul_zero, neg_zero]
      by_contra hneg
      push_neg at hneg
      set I := ∫ ω, (w ω - Wt) * (Y ω - EY) ∂μ
      have hK1 : 0 < K + 1 := by linarith
      have := key ((-I) / (K + 1)) (div_pos (by linarith) hK1)
      rw [← hV, zero_div, add_zero] at this
      have e : (-I) / (K + 1) * K / 2 ≤ -I / 2 := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [div_le_iff₀ hK1]; nlinarith
      linarith
    · rcases eq_or_lt_of_le hK0 with hK' | hK'
      · -- K = 0 impossible since ∫ w^2 > 0
        exfalso
        have : 0 < ∫ ω, w ω ^ 2 ∂μ := by
          have hpos : ∀ ω, 0 < w ω ^ 2 := fun ω => by positivity
          have iw2 : Integrable (fun ω => w ω ^ 2) μ :=
            bint _ (hwm.pow_const 2) ((Real.exp (2 * B)) ^ 2) (fun ω => by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hwb ω) 2)
          exact integral_pos_iff_support_of_nonneg (fun ω => (hpos ω).le) iw2 |>.mpr (by
            have : Function.support (fun ω => w ω ^ 2) = Set.univ := by
              ext ω; simp only [Function.mem_support, Set.mem_univ, iff_true]
              exact (hpos ω).ne'
            rw [this]; simp)
        linarith
      · have hs : 0 < Real.sqrt V / Real.sqrt K := div_pos (Real.sqrt_pos.mpr hV)
          (Real.sqrt_pos.mpr hK')
        have := key _ hs
        have e : (Real.sqrt V / Real.sqrt K * K + V / (Real.sqrt V / Real.sqrt K)) / 2 =
            Real.sqrt K * Real.sqrt V := by
          have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK'
          have hsV : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
          have hk : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0
          have hv : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV0
          generalize Real.sqrt K = a at hsK hk ⊢
          generalize Real.sqrt V = c at hsV hv ⊢
          rw [← hk, ← hv]
          field_simp
          ring
        rw [e] at this; exact this
  -- combine
  have hmain : ∫ ω, w ω * Real.exp (-Y ω) ∂μ ≤
      Wt * Real.exp (-EY + Real.sqrt K * Real.sqrt V + Ymax ^ 2) := by
    have hsq : 0 ≤ Real.sqrt K * Real.sqrt V := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 : ∫ ω, w ω * Real.exp (-Y ω) ∂μ ≤
        Wt * (1 + (-EY + Real.sqrt K * Real.sqrt V + Ymax ^ 2)) := by
      have := le_trans hstep1 (le_of_eq hsplit)
      rw [hcov] at this
      have hWY : Real.sqrt K * Real.sqrt V ≤ Wt * (Real.sqrt K * Real.sqrt V) := by
        nlinarith
      nlinarith [hY2, hcs, hW1, sq_nonneg Ymax]
    calc _ ≤ Wt * (1 + (-EY + Real.sqrt K * Real.sqrt V + Ymax ^ 2)) := h1
      _ ≤ Wt * Real.exp (-EY + Real.sqrt K * Real.sqrt V + Ymax ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have := Real.add_one_le_exp (-EY + Real.sqrt K * Real.sqrt V + Ymax ^ 2); linarith
  -- rewrite LHS and RHS
  have hL : ∫ ω, Real.exp (X ω - Y ω) ∂μ = Real.exp EX * ∫ ω, w ω * Real.exp (-Y ω) ∂μ := by
    rw [← integral_const_mul]; congr 1; ext ω
    simp only [hw]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hR : ∫ ω, Real.exp (X ω) ∂μ = Real.exp EX * Wt := by
    rw [hWt, ← integral_const_mul]; congr 1; ext ω
    simp only [hw]; rw [← Real.exp_add]; congr 1; ring
  rw [hL, hR, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmain (le_of_lt (Real.exp_pos _))
