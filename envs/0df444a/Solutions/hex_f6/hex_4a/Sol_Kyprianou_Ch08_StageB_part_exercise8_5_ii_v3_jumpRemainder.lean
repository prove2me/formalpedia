-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_jumpRemainder
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T13:49:28.847543+00:00
-- url     : https://prove2.me/submissions/11b7bb76-c1c6-4c15-be6c-b2b1993e819f

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution :
    ∀ (ν : Measure ℝ),
  ν (Set.Ici (0 : ℝ)) = 0 →
  (∫⁻ y : ℝ, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν) < ⊤ →
  Tendsto
    (fun β : ℝ => (∫ y in Set.Iio (0 : ℝ),
      (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2)
    atTop (𝓝 0) := by
  intro ν _hsupp hmin
  set F : ℝ → ℝ → ℝ := fun β y => Real.exp (β * y) - 1 - (if -1 < y then β * y else 0) with hF
  have hFmeas : ∀ β : ℝ, Measurable (F β) := by
    intro β
    have h1 : Measurable (fun y : ℝ => Real.exp (β * y)) :=
      Real.measurable_exp.comp (measurable_const.mul measurable_id)
    have h2 : Measurable (fun y : ℝ => if -1 < y then β * y else 0) := by
      refine Measurable.piecewise measurableSet_Ioi ?_ ?_
      · exact measurable_const.mul measurable_id
      · exact measurable_const
    exact (h1.sub measurable_const).sub h2
  -- ν (Iic (-1)) is finite, since min 1 (y^2) = 1 there
  have hIic_fin : ν (Set.Iic (-1 : ℝ)) < ⊤ := by
    have h1 : ν (Set.Iic (-1 : ℝ))
        = ∫⁻ y in Set.Iic (-1 : ℝ), ENNReal.ofReal (min 1 (y ^ 2)) ∂ν := by
      rw [← MeasureTheory.setLIntegral_one (Set.Iic (-1 : ℝ))]
      refine setLIntegral_congr_fun measurableSet_Iic (fun y hy => ?_)
      have hy2 : (1 : ℝ) ≤ y ^ 2 := by
        have hy' : y ≤ -1 := hy
        have h3 : (1 : ℝ) ≤ |y| := le_abs.2 (Or.inr (by linarith [hy']))
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ |y| ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
          _ = y ^ 2 := sq_abs y
      simp [min_eq_left hy2]
    rw [h1]
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hmin
  -- y^2 is integrable on Ioo (-1) 0
  have hy2int : IntegrableOn (fun y : ℝ => y ^ 2) (Set.Ioo (-1) 0) ν := by
    refine ⟨(measurable_id.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun y => sq_nonneg y))]
    have e : (∫⁻ a in Set.Ioo (-1) 0, ENNReal.ofReal (a ^ 2) ∂ν)
        = ∫⁻ a in Set.Ioo (-1) 0, ENNReal.ofReal (min 1 (a ^ 2)) ∂ν := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun y hy => ?_)
      have h1 : (0 : ℝ) ≤ (1 - y) * (1 + y) :=
        mul_nonneg (by linarith [hy.2]) (by linarith [hy.1])
      have hy2 : y ^ 2 ≤ 1 := by nlinarith
      rw [min_eq_right hy2]
    rw [e]
    exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hmin
  -- pointwise exp bound: 0 ≤ e^{-s} - 1 + s ≤ s^2 for s ≥ 0
  have hexp_bnd : ∀ s : ℝ, 0 ≤ s → 0 ≤ Real.exp (-s) - 1 + s ∧ Real.exp (-s) - 1 + s ≤ s ^ 2 := by
    intro s hs
    have h1 : -s + 1 ≤ Real.exp (-s) := Real.add_one_le_exp (-s)
    have e1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
    have e3 : Real.exp (-s) ≤ (1 + s)⁻¹ := by
      rw [Real.exp_neg, add_comm (1 : ℝ) s]
      exact (inv_le_inv₀ (Real.exp_pos s) (by linarith)).2 e1
    have e4 : (1 + s)⁻¹ - 1 + s ≤ s ^ 2 := by
      have h5 : (1 + s)⁻¹ - 1 + s = s ^ 2 / (1 + s) := by
        have hne : (1 : ℝ) + s ≠ 0 := by linarith
        field_simp
        ring
      rw [h5, div_le_iff₀ (by linarith : (0 : ℝ) < 1 + s)]
      nlinarith [sq_nonneg s, hs]
    exact ⟨by linarith, by linarith⟩
  -- pointwise bound on the small-jump part
  have hFbnd : ∀ β y : ℝ, 1 ≤ β → y ∈ Set.Ioo (-1) 0 → ‖F β y / β ^ 2‖ ≤ y ^ 2 := by
    intro β y hβ hy
    have hy1 : -1 < y := hy.1
    have hy0 : y < 0 := hy.2
    have hβ0 : (0 : ℝ) < β := lt_of_lt_of_le one_pos hβ
    have hif : (if -1 < y then β * y else 0) = β * y := if_pos hy1
    have hFs : F β y = Real.exp (-(β * (-y))) - 1 + β * (-y) := by
      simp only [hF, hif]
      rw [show β * y = -(β * -y) by ring, sub_neg_eq_add]
    have hs : (0 : ℝ) ≤ β * (-y) := mul_nonneg hβ0.le (by linarith)
    have hb := hexp_bnd (β * (-y)) hs
    have hFnn : 0 ≤ F β y := by rw [hFs]; linarith [hb.1]
    have hFle : F β y ≤ (β * (-y)) ^ 2 := by rw [hFs]; linarith [hb.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hFnn (sq_nonneg β))]
    calc F β y / β ^ 2 ≤ (β * (-y)) ^ 2 / β ^ 2 :=
          (div_le_div_iff_of_pos_right (pow_pos hβ0 2)).2 hFle
      _ = y ^ 2 := by
          rw [div_eq_iff (pow_pos hβ0 2).ne']
          ring
  -- pointwise bound on the large-jump part
  have hFbig : ∀ β y : ℝ, 0 ≤ β → y ≤ -1 → ‖F β y‖ ≤ 1 := by
    intro β y hβ hy
    have hif : (if -1 < y then β * y else 0) = 0 := if_neg (not_lt.2 hy)
    have h1 : β * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)
    have h2 : Real.exp (β * y) ≤ 1 := Real.exp_le_one_iff.2 h1
    have h3 : 0 < Real.exp (β * y) := Real.exp_pos _
    simp only [hF, hif, sub_zero]
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith : Real.exp (β * y) - 1 ≤ 0)]
    linarith
  -- integrability on the large-jump part
  have hIntIic : ∀ β : ℝ, 0 ≤ β → IntegrableOn (F β) (Set.Iic (-1)) ν := by
    intro β hβ
    have hfinIic : IsFiniteMeasure (ν.restrict (Set.Iic (-1 : ℝ))) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    refine MeasureTheory.Integrable.of_bound (hFmeas β).aestronglyMeasurable 1 ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iic] with y hy
    exact hFbig β y hβ hy
  -- small-jump part tends to 0, by dominated convergence
  have hA : Tendsto (fun β => (∫ y in Set.Ioo (-1) 0, F β y ∂ν) / β ^ 2) atTop (𝓝 0) := by
    have hlim : ∀ᵐ y ∂(ν.restrict (Set.Ioo (-1) 0)),
        Tendsto (fun β : ℝ => F β y / β ^ 2) atTop (𝓝 0) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
      have hy1 : -1 < y := hy.1
      have hy0 : y < 0 := hy.2
      have htop : Tendsto (fun β : ℝ => β * y) atTop atBot := by
        have h1 : Tendsto (fun β : ℝ => (-y) * β) atTop atTop :=
          tendsto_id.const_mul_atTop (neg_pos.2 hy0)
        have h2 := tendsto_neg_atTop_atBot.comp h1
        exact Tendsto.congr (fun β => by simp only [Function.comp_apply]; ring) h2
      have hexp : Tendsto (fun β : ℝ => Real.exp (β * y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp htop
      have hinv : Tendsto (fun β : ℝ => (β ^ 2)⁻¹) atTop (𝓝 0) :=
        (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).inv_tendsto_atTop
      have g1 : Tendsto (fun β : ℝ => Real.exp (β * y) / β ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun β : ℝ => Real.exp (β * y) * (β ^ 2)⁻¹) atTop (𝓝 (0 * 0)) :=
          hexp.mul hinv
        simpa [div_eq_mul_inv] using h1
      have g2 : Tendsto (fun β : ℝ => (1 : ℝ) / β ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
      have g3 : Tendsto (fun β : ℝ => y / β) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have g4 : Tendsto (fun β : ℝ => Real.exp (β * y) / β ^ 2 - 1 / β ^ 2 - y / β)
          atTop (𝓝 (0 - 0 - 0)) := (g1.sub g2).sub g3
      refine Tendsto.congr' ?_ (by simpa using g4)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      have hβ0 : (0 : ℝ) < β := lt_of_lt_of_le one_pos hβ
      have hif : (if -1 < y then β * y else 0) = β * y := if_pos hy1
      simp only [hF, hif]
      field_simp
    have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := ν.restrict (Set.Ioo (-1) 0)) (l := atTop)
      (F := fun β y => F β y / β ^ 2) (f := fun _ : ℝ => (0 : ℝ))
      (bound := fun y : ℝ => y ^ 2)
      (Filter.Eventually.of_forall (fun β => ((hFmeas β).div_const _).aestronglyMeasurable))
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
          exact hFbnd β y hβ hy)
      hy2int hlim
    have hval : (∫ _y : ℝ, (0 : ℝ) ∂(ν.restrict (Set.Ioo (-1) 0))) = 0 := by simp
    rw [hval] at hDCT
    exact Tendsto.congr (fun β => by simp only [div_eq_mul_inv, MeasureTheory.integral_mul_const]) hDCT
  -- large-jump part tends to 0, by a direct bound
  have hB : Tendsto (fun β => (∫ y in Set.Iic (-1), F β y ∂ν) / β ^ 2) atTop (𝓝 0) := by
    have hnorm : ∀ β : ℝ, 0 ≤ β → ‖∫ y in Set.Iic (-1), F β y ∂ν‖ ≤ (ν (Set.Iic (-1))).toReal := by
      intro β hβ
      calc ‖∫ y in Set.Iic (-1), F β y ∂ν‖
          ≤ ∫ y in Set.Iic (-1), ‖F β y‖ ∂ν := norm_integral_le_integral_norm (F β)
        _ ≤ ∫ _y in Set.Iic (-1), (1 : ℝ) ∂ν :=
            setIntegral_mono_on (hIntIic β hβ).norm
              (integrableOn_const (hs := ne_of_lt hIic_fin)) measurableSet_Iic
              (fun y hy => hFbig β y hβ hy)
        _ = (ν (Set.Iic (-1))).toReal := by
            rw [setIntegral_const, smul_eq_mul,
              show ν.real (Set.Iic (-1)) = (ν (Set.Iic (-1))).toReal from rfl, mul_one]
    have hg : Tendsto (fun β : ℝ => (ν (Set.Iic (-1))).toReal / β ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
    have hsqueeze : Tendsto (fun β => ‖(∫ y in Set.Iic (-1), F β y ∂ν) / β ^ 2‖)
        atTop (𝓝 0) := by
      refine squeeze_zero' (Filter.Eventually.of_forall fun β => norm_nonneg _) ?_ hg
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      have hβ0 : (0 : ℝ) < β := lt_of_lt_of_le one_pos hβ
      rw [norm_div]
      have e : ‖β ^ 2‖ = β ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg β)]
      rw [e]
      exact (div_le_div_iff_of_pos_right (pow_pos hβ0 2)).2 (hnorm β hβ0.le)
    exact tendsto_zero_iff_norm_tendsto_zero.2 hsqueeze
  -- split and combine
  have hsplit : ∀ᶠ β in atTop, (∫ y in Set.Iio (0 : ℝ), F β y ∂ν) / β ^ 2
      = (∫ y in Set.Ioo (-1) 0, F β y ∂ν) / β ^ 2
        + (∫ y in Set.Iic (-1), F β y ∂ν) / β ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβ0 : (0 : ℝ) ≤ β := by linarith
    have hIntIoo : IntegrableOn (F β) (Set.Ioo (-1) 0) ν := by
      have hG : Integrable (fun y => F β y / β ^ 2) (ν.restrict (Set.Ioo (-1) 0)) := by
        refine MeasureTheory.Integrable.mono' hy2int
          ((hFmeas β).div_const _).aestronglyMeasurable ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with y hy
        refine (hFbnd β y hβ hy).trans_eq ?_
        first | (rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg y)]) | rfl
      have hFeq : (F β) = fun y => β ^ 2 * (F β y / β ^ 2) := by
        funext y
        rw [mul_comm, div_mul_cancel₀]
        exact pow_ne_zero 2 (by linarith : β ≠ 0)
      rw [hFeq]
      exact hG.const_mul _
    have h := MeasureTheory.setIntegral_union
      (Set.disjoint_left.2 (fun y hy1 hy2 => (not_lt.2 hy1) hy2.1))
      measurableSet_Ioo (hIntIic β hβ0) hIntIoo
    have hunion : Set.Iio (0 : ℝ) = Set.Iic (-1) ∪ Set.Ioo (-1) 0 :=
      (Set.Iic_union_Ioo_eq_Iio (by norm_num : (-1 : ℝ) < 0)).symm
    have h2 : (∫ y in Set.Iic (-1) ∪ Set.Ioo (-1) 0, F β y ∂ν)
        = ∫ y in Set.Ioo (-1) 0, F β y ∂ν + ∫ y in Set.Iic (-1), F β y ∂ν := by
      rw [add_comm]
      exact h
    rw [hunion, h2, add_div]
  have hsplit' : (fun β => (∫ y in Set.Iio (0 : ℝ), F β y ∂ν) / β ^ 2)
      =ᶠ[atTop] (fun β => (∫ y in Set.Ioo (-1) 0, F β y ∂ν) / β ^ 2
        + (∫ y in Set.Iic (-1), F β y ∂ν) / β ^ 2) := hsplit
  have hgoal : Tendsto (fun β => (∫ y in Set.Iio (0 : ℝ), F β y ∂ν) / β ^ 2)
      atTop (𝓝 0) :=
    Tendsto.congr' hsplit'.symm (by simpa using hA.add hB)
  exact hgoal
