-- Prove2me | solution 1 for Arxiv1506_04764.eq29_standard_vczt_recovered
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T18:22:18.350031+00:00
-- url     : https://prove2.me/submissions/4052f733-0eae-4c77-b759-7c13ebd1819f

import Mathlib
import Definitions.hex_87.hex_bc.Def_Arxiv1506_04764_Basic

open MeasureTheory Complex Arxiv1506_04764

private lemma continuous_len : Continuous len := by
  unfold len
  apply Real.continuous_sqrt.comp
  have : (fun x : V3 => dotProduct x x) = fun x => ∑ i : Fin 3, x i * x i := by
    funext x; rfl
  rw [this]
  fun_prop

private lemma measurable_unitVec : Measurable unitVec := by
  unfold unitVec
  exact (continuous_len.measurable.inv).smul measurable_id

private lemma measurable_tau0 (c : ℝ) (r1 r2 : V3) :
    Measurable (fun r'' : V3 => dotProduct (r2 - r1) (unitVec (r1 - r'')) / c) := by
  have hdot : Measurable (fun r'' : V3 => dotProduct (r2 - r1) (unitVec (r1 - r''))) := by
    have : (fun r'' : V3 => dotProduct (r2 - r1) (unitVec (r1 - r''))) =
        fun r'' => ∑ i : Fin 3, (r2 - r1) i * unitVec (r1 - r'') i := by
      funext r''; rfl
    rw [this]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_pi_apply i).comp (measurable_unitVec.comp (measurable_const.sub measurable_id)))
  exact hdot.div_const c

private lemma dotProduct_sq_le (x y : V3) :
    (dotProduct x y) ^ 2 ≤ dotProduct x x * dotProduct y y := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
    sq_nonneg (x 0 * y 2 - x 2 * y 0),
    sq_nonneg (x 1 * y 2 - x 2 * y 1)]

private lemma dotProduct_self_nonneg (x : V3) : 0 ≤ dotProduct x x := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

private lemma dotProduct_unitVec_self_le_one (x : V3) :
    dotProduct (unitVec x) (unitVec x) ≤ 1 := by
  dsimp only [unitVec, len]
  by_cases hx : dotProduct x x = 0
  · rw [hx]
    simp [dotProduct]
  · have hpos : 0 < dotProduct x x := lt_of_le_of_ne (dotProduct_self_nonneg x) (Ne.symm hx)
    have hsq : Real.sqrt (dotProduct x x) ^ 2 = dotProduct x x := Real.sq_sqrt hpos.le
    have hcalc : dotProduct ((Real.sqrt (dotProduct x x))⁻¹ • x)
        ((Real.sqrt (dotProduct x x))⁻¹ • x) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc (Real.sqrt (dotProduct x x))⁻¹ * ((Real.sqrt (dotProduct x x))⁻¹ * dotProduct x x)
          = (Real.sqrt (dotProduct x x) ^ 2)⁻¹ * dotProduct x x := by ring
        _ = (dotProduct x x)⁻¹ * dotProduct x x := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    exact hcalc.le

private lemma abs_dotProduct_unitVec_le (v x : V3) :
    |dotProduct v (unitVec x)| ≤ len v := by
  have hcs := dotProduct_sq_le v (unitVec x)
  have hu := dotProduct_unitVec_self_le_one x
  have hnn := dotProduct_self_nonneg v
  have hlen_sq : len v ^ 2 = dotProduct v v := Real.sq_sqrt hnn
  have hsq : (dotProduct v (unitVec x)) ^ 2 ≤ len v ^ 2 := by nlinarith
  have hlen_nn : 0 ≤ len v := Real.sqrt_nonneg _
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (dotProduct v (unitVec x))]

private lemma sub_sin_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - Real.sin x := by
  have hmono : MonotoneOn (fun t : ℝ => t - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro t _
      have hd : HasDerivAt (fun u : ℝ => u - Real.sin u) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]
      linarith [Real.cos_le_one t]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simpa using h

private lemma sub_sin_le_cube_div_six {x : ℝ} (hx : 0 ≤ x) : x - Real.sin x ≤ x ^ 3 / 6 := by
  have hstep1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ 2 / 2 - 1 + Real.cos t := by
    intro t ht
    have hmono : MonotoneOn (fun u : ℝ => u ^ 2 / 2 - 1 + Real.cos u) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro u hu
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - 1) u u := by
          have := ((hasDerivAt_pow 2 u).div_const 2).sub_const 1
          simpa using this
        have h2 : HasDerivAt (fun s : ℝ => Real.cos s) (-Real.sin u) u := Real.hasDerivAt_cos u
        have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - 1 + Real.cos s) (u - Real.sin u) u := by
          have hadd := h1.fun_add h2
          rwa [← sub_eq_add_neg] at hadd
        rw [hd.deriv]
        exact sub_sin_nonneg_of_nonneg (le_of_lt (by simpa using hu))
    have h := hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht
    simpa using h
  have hmono2 : MonotoneOn (fun u : ℝ => u ^ 3 / 6 - (u - Real.sin u)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro u hu
      have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (u ^ 2 / 2) u := by
        have h0 := (hasDerivAt_pow 3 u).div_const 6
        have heq : ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 6 = u ^ 2 / 2 := by norm_num; ring
        rwa [heq] at h0
      have h2 : HasDerivAt (fun s : ℝ => s - Real.sin s) (1 - Real.cos u) u :=
        (hasDerivAt_id u).sub (Real.hasDerivAt_sin u)
      have hd : HasDerivAt (fun s : ℝ => s ^ 3 / 6 - (s - Real.sin s))
          (u ^ 2 / 2 - 1 + Real.cos u) u := by
        have hsub := h1.sub h2
        have heq : u ^ 2 / 2 - (1 - Real.cos u) = u ^ 2 / 2 - 1 + Real.cos u := by ring
        rwa [heq] at hsub
      rw [hd.deriv]
      exact hstep1 u (le_of_lt (by simpa using hu))
  have h := hmono2 (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, sub_self] at h
  linarith

private lemma abs_sinc_sub_one_le (x : ℝ) : |Real.sinc x - 1| ≤ x ^ 2 / 6 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx]
    have hnum : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
      rcases le_total 0 x with h | h
      · have h1 := sub_sin_nonneg_of_nonneg h
        have h2 := sub_sin_le_cube_div_six h
        rw [abs_of_nonpos (by linarith), abs_of_nonneg h]
        linarith
      · have hneg : 0 ≤ -x := by linarith
        have h1 := sub_sin_nonneg_of_nonneg hneg
        have h2 := sub_sin_le_cube_div_six hneg
        rw [Real.sin_neg] at h1 h2
        rw [abs_of_nonneg (by linarith), abs_of_nonpos h]
        linarith
    have hrewrite : Real.sin x / x - 1 = (Real.sin x - x) / x := by
      field_simp [hx]
    rw [hrewrite, abs_div]
    have habs_pos : 0 < |x| := abs_pos.mpr hx
    calc |Real.sin x - x| / |x|
        ≤ (|x| ^ 3 / 6) / |x| := div_le_div_of_nonneg_right hnum habs_pos.le
      _ = |x| ^ 2 / 6 := by field_simp [habs_pos.ne']
      _ = x ^ 2 / 6 := by rw [sq_abs]

private lemma abs_sinc_le_one (x : ℝ) : |Real.sinc x| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx, abs_div]
    have hpos : 0 < |x| := abs_pos.mpr hx
    rw [div_le_one hpos]
    exact Real.abs_sin_le_abs

theorem solution :
    ∃ M δ : ℝ, 0 < δ ∧ ∀ (lc Tc mu0 omega0 b c : ℝ) (S : V3 → ℝ) (r1 r2 : V3),
      0 < lc → 0 < Tc → 0 < mu0 → 0 < omega0 → 0 < b → 0 < c → (∀ r, 0 ≤ S r) →
      Integrable (fun r'' => S r'' / (len (r1 - r'') * len (r2 - r''))) →
      b * len (r2 - r1) / c ≤ δ →
      ‖corrEq28 (constK lc b omega0 mu0 Tc) omega0 b c S r1 r2 0 -
          corrVCZ (constK lc b omega0 mu0 Tc) omega0 c S r1 r2‖ ≤
        M * (b * len (r2 - r1) / c) ^ 2 *
          (constK lc b omega0 mu0 Tc * ∫ r'', S r'' / (len (r1 - r'') * len (r2 - r''))) := by
  refine ⟨1 / 24, 1, zero_lt_one, ?_⟩
  intro lc Tc mu0 omega0 b c S r1 r2 hlc hTc hmu0 homega0 hb hc hS hint _hdelta
  set K := constK lc b omega0 mu0 Tc
  set g : V3 → ℝ := fun r'' => S r'' / (len (r1 - r'') * len (r2 - r''))
  set tau0 : V3 → ℝ := fun r'' => dotProduct (r2 - r1) (unitVec (r1 - r'')) / c
  have hK_nn : 0 ≤ K := by
    dsimp only [K, constK]
    positivity
  have hg_nn : ∀ r'', 0 ≤ g r'' := fun r'' =>
    div_nonneg (hS r'') (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have htau_eq : ∀ r'', tauEq28 c r1 r2 r'' 0 = tau0 r'' := by
    intro r''; dsimp only [tauEq28, tau0]; ring
  have hmeas_g : AEStronglyMeasurable (fun r'' => ((g r'' : ℝ) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable
  have hmeas_tau : Measurable tau0 := measurable_tau0 c r1 r2
  have hmeas_exp : AEStronglyMeasurable
      (fun r'' => Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ))) volume := by
    have hm : Measurable (fun r'' => I * ((omega0 * tau0 r'' : ℝ) : ℂ)) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hmeas_tau))
    exact (Complex.continuous_exp.measurable.comp hm).aestronglyMeasurable
  have hmeas_sinc : AEStronglyMeasurable
      (fun r'' => ((Real.sinc (b / 2 * tau0 r'') : ℝ) : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sinc.measurable.comp (measurable_const.mul hmeas_tau))).aestronglyMeasurable
  have hint_vcz : Integrable (fun r'' =>
      ((g r'' : ℝ) : ℂ) * Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ))) := by
    refine hint.norm.mono' (hmeas_g.mul hmeas_exp) (Filter.Eventually.of_forall fun r'' => ?_)
    rw [norm_mul, Complex.norm_real]
    have hexp : ‖Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  have hint_eq28 : Integrable (fun r'' =>
      ((g r'' : ℝ) : ℂ) * Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ)) *
        ((Real.sinc (b / 2 * tau0 r'') : ℝ) : ℂ)) := by
    refine hint.norm.mono' ((hmeas_g.mul hmeas_exp).mul hmeas_sinc)
      (Filter.Eventually.of_forall fun r'' => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    have hexp : ‖Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
    have hsinc : ‖Real.sinc (b / 2 * tau0 r'')‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact abs_sinc_le_one _
    calc ‖g r''‖ * ‖Real.sinc (b / 2 * tau0 r'')‖ ≤ ‖g r''‖ * 1 :=
          mul_le_mul_of_nonneg_left hsinc (norm_nonneg _)
      _ = ‖g r''‖ := mul_one _
  have hdiff : corrEq28 K omega0 b c S r1 r2 0 - corrVCZ K omega0 c S r1 r2 =
      (K : ℂ) * ∫ r'', ((g r'' : ℝ) : ℂ) * Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ)) *
        ((Real.sinc (b / 2 * tau0 r'') - 1 : ℝ) : ℂ) := by
    dsimp only [corrEq28, corrVCZ]
    simp_rw [htau_eq]
    rw [← mul_sub, ← integral_sub hint_eq28 hint_vcz]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun r'' => ?_)
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK_nn]
  have hbound : ‖∫ r'', ((g r'' : ℝ) : ℂ) * Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ)) *
      ((Real.sinc (b / 2 * tau0 r'') - 1 : ℝ) : ℂ)‖ ≤
      (1 / 24 * (b * len (r2 - r1) / c) ^ 2) * ∫ r'', g r'' := by
    calc ‖∫ r'', ((g r'' : ℝ) : ℂ) * Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ)) *
            ((Real.sinc (b / 2 * tau0 r'') - 1 : ℝ) : ℂ)‖
        ≤ ∫ r'', ‖((g r'' : ℝ) : ℂ) * Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ)) *
            ((Real.sinc (b / 2 * tau0 r'') - 1 : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ r'', (1 / 24 * (b * len (r2 - r1) / c) ^ 2) * g r'' := by
          refine integral_mono ?_ (hint.const_mul _) fun r'' => ?_
          · exact (hint_eq28.sub hint_vcz).norm.congr (Filter.Eventually.of_forall fun r'' => by
              dsimp only [Pi.sub_apply]; congr 1; push_cast; ring)
          · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (hg_nn r''), Real.norm_eq_abs]
            have hexp : ‖Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ))‖ = 1 := by
              rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
            rw [hexp, mul_one]
            have hsinc := abs_sinc_sub_one_le (b / 2 * tau0 r'')
            have htau_bound : |tau0 r''| ≤ len (r2 - r1) / c := by
              dsimp only [tau0]
              rw [abs_div, abs_of_pos hc]
              exact div_le_div_of_nonneg_right (abs_dotProduct_unitVec_le (r2 - r1) (r1 - r'')) hc.le
            have hsq : (b / 2 * tau0 r'') ^ 2 / 6 ≤ 1 / 24 * (b * len (r2 - r1) / c) ^ 2 := by
              have htau_sq : (tau0 r'') ^ 2 ≤ (len (r2 - r1) / c) ^ 2 := by
                rw [← sq_abs]
                exact sq_le_sq' (by linarith [abs_nonneg (tau0 r'')]) htau_bound
              have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
              calc (b / 2 * tau0 r'') ^ 2 / 6
                  = (b ^ 2 / 24) * (tau0 r'') ^ 2 := by ring
                _ ≤ (b ^ 2 / 24) * (len (r2 - r1) / c) ^ 2 :=
                    mul_le_mul_of_nonneg_left htau_sq (by positivity)
                _ = 1 / 24 * (b * len (r2 - r1) / c) ^ 2 := by ring
            have hcoef : |Real.sinc (b / 2 * tau0 r'') - 1| ≤
                1 / 24 * (b * len (r2 - r1) / c) ^ 2 := le_trans hsinc hsq
            calc g r'' * |Real.sinc (b / 2 * tau0 r'') - 1|
                ≤ g r'' * (1 / 24 * (b * len (r2 - r1) / c) ^ 2) :=
                  mul_le_mul_of_nonneg_left hcoef (hg_nn r'')
              _ = 1 / 24 * (b * len (r2 - r1) / c) ^ 2 * g r'' := mul_comm _ _
      _ = 1 / 24 * (b * len (r2 - r1) / c) ^ 2 * ∫ r'', g r'' := integral_const_mul _ _
  calc K * ‖∫ r'', ((g r'' : ℝ) : ℂ) * Complex.exp (I * ((omega0 * tau0 r'' : ℝ) : ℂ)) *
          ((Real.sinc (b / 2 * tau0 r'') - 1 : ℝ) : ℂ)‖
      ≤ K * (1 / 24 * (b * len (r2 - r1) / c) ^ 2 * ∫ r'', g r'') :=
        mul_le_mul_of_nonneg_left hbound hK_nn
    _ = 1 / 24 * (b * len (r2 - r1) / c) ^ 2 * (K * ∫ r'', g r'') := by ring
