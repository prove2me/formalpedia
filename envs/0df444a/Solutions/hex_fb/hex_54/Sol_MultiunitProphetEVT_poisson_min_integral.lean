-- Prove2me | solution 1 for MultiunitProphetEVT.poisson_min_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:51:41.214384+00:00
-- url     : https://prove2.me/submissions/4814b875-0b35-4561-815a-478577f43b0d

import Mathlib

open MeasureTheory Set Real Filter
open scoped ENNReal

namespace P2Aux

/-- `F_j(x) = P(Poi(x) ≤ j)`. -/
noncomputable def Fj (j : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (j + 1), Real.exp (-x) * x ^ m / (m.factorial : ℝ)

lemma hasDerivAt_Fj (j : ℕ) (x : ℝ) :
    HasDerivAt (Fj j) (-(Real.exp (-x) * x ^ j / (j.factorial : ℝ))) x := by
  induction j with
  | zero =>
    have : Fj 0 = fun x => Real.exp (-x) := by ext x; simp [Fj]
    rw [this]
    have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    exact this.congr_deriv (by simp)
  | succ j ih =>
    have hF : Fj (j + 1) = fun x => Fj j x + Real.exp (-x) * x ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      ext x; simp only [Fj]; rw [Finset.sum_range_succ]
    rw [hF]
    have he : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-x)) x := by
      have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      exact this.congr_deriv (by simp)
    have hp : HasDerivAt (fun x : ℝ => x ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * x ^ j) x := by
      simpa using hasDerivAt_pow (j + 1) x
    have h2 := ((he.mul hp).div_const ((j + 1).factorial : ℝ))
    refine (ih.add h2).congr_deriv ?_
    rw [Nat.factorial_succ]
    push_cast
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

lemma Fj_zero (j : ℕ) : Fj j 0 = 1 := by
  unfold Fj
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [zero_pow hm]
  · intro h; simp at h

lemma one_sub_Fj (j : ℕ) (x : ℝ) :
    1 - Fj j x = ∫ s in (0 : ℝ)..x, Real.exp (-s) * s ^ j / (j.factorial : ℝ) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt (fun s => -Fj j s)
      (Real.exp (-s) * s ^ j / (j.factorial : ℝ)) s := by
    intro s _
    exact (hasDerivAt_Fj j s).neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [Fj_zero]; ring
  · apply Continuous.intervalIntegrable
    fun_prop

/-- `k - Σ_{m<k} (k - m) e^{-x} x^m/m! = Σ_{j<k} (1 - F_j(x))`. -/
lemma gk_eq (k : ℕ) (x : ℝ) :
    (k : ℝ) - ∑ m ∈ Finset.range k, ((k : ℝ) - m) * Real.exp (-x) * x ^ m / (m.factorial : ℝ) =
      ∑ j ∈ Finset.range k, (1 - Fj j x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun j => 1 - Fj j x), ← ih]
    have e : ∀ m ∈ Finset.range (k + 1),
        (((k + 1 : ℕ) : ℝ) - m) * Real.exp (-x) * x ^ m / (m.factorial : ℝ) =
          ((k : ℝ) - m) * Real.exp (-x) * x ^ m / (m.factorial : ℝ) +
            Real.exp (-x) * x ^ m / (m.factorial : ℝ) := by
      intro m _; push_cast; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_range_succ
      (fun m => ((k : ℝ) - m) * Real.exp (-x) * x ^ m / (m.factorial : ℝ))]
    unfold Fj
    push_cast
    ring


lemma lint_tail (γ : ℝ) (hγ : 0 < γ) {s : ℝ} (hs : 0 < s) :
    ∫⁻ x in Ioi 0, (if s ≤ x then ENNReal.ofReal (γ * x ^ (-γ - 1)) else 0) =
      ENNReal.ofReal (s ^ (-γ)) := by
  have hfun : (fun x : ℝ => if s ≤ x then ENNReal.ofReal (γ * x ^ (-γ - 1)) else 0) =
      (Ici s).indicator (fun x => ENNReal.ofReal (γ * x ^ (-γ - 1))) := by
    ext x; simp [Set.indicator, Set.mem_Ici]
  rw [hfun, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    show Ici s ∩ Ioi 0 = Ici s from inter_eq_left.mpr (fun x hx => lt_of_lt_of_le hs hx),
    ← restrict_Ioi_eq_restrict_Ici]
  have hint : IntegrableOn (fun x : ℝ => γ * x ^ (-γ - 1)) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hs).const_mul γ
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hs]
    congr 1
    rw [show -γ - 1 + 1 = -γ by ring]
    field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have : 0 < x := lt_trans hs hx
    show 0 ≤ γ * x ^ (-γ - 1)
    positivity

lemma int_j (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (j : ℕ) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (γ * x ^ (-γ - 1) * (1 - Fj j x)) =
      ENNReal.ofReal (Real.Gamma (j + 1 - γ) / (j.factorial : ℝ)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s => Real.exp (-s) * s ^ j / (j.factorial : ℝ) :=
    ⟨_, rfl⟩
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hf0 : ∀ s, 0 ≤ s → 0 ≤ f s := by
    intro s hs; rw [hf]; positivity
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ → ℝ≥0∞, H = fun x s =>
      if s ≤ x then ENNReal.ofReal (γ * x ^ (-γ - 1)) * ENNReal.ofReal (f s) else 0 := ⟨_, rfl⟩
  have h1 : EqOn (fun x => ENNReal.ofReal (γ * x ^ (-γ - 1) * (1 - Fj j x)))
      (fun x => ∫⁻ s in Ioi 0, H x s) (Ioi 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hc : 0 ≤ γ * x ^ (-γ - 1) := by positivity
    simp only
    rw [one_sub_Fj, intervalIntegral.integral_of_le hx0.le, ← hf, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal]
    · have hH' : (fun s => H x s) = (Iic x).indicator
          (fun s => ENNReal.ofReal (γ * x ^ (-γ - 1)) * ENNReal.ofReal (f s)) := by
        ext s; rw [hH]; simp [Set.indicator, Set.mem_Iic]
      rw [hH', lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioc (fun s _ => ?_)
      exact ENNReal.ofReal_mul hc
    · exact (hfc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs => ?_)
      exact mul_nonneg hc (hf0 s hs.1.le)
  have hHm : Measurable (Function.uncurry H) := by
    rw [hH]
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    refine (ENNReal.measurable_ofReal.comp ?_).mul (ENNReal.measurable_ofReal.comp ?_)
    · exact measurable_const.mul (measurable_fst.pow_const _)
    · exact hfc.measurable.comp measurable_snd
  calc ∫⁻ x in Ioi 0, ENNReal.ofReal (γ * x ^ (-γ - 1) * (1 - Fj j x))
      = ∫⁻ x in Ioi 0, ∫⁻ s in Ioi 0, H x s := setLIntegral_congr_fun measurableSet_Ioi h1
    _ = ∫⁻ s in Ioi 0, ∫⁻ x in Ioi 0, H x s := lintegral_lintegral_swap hHm.aemeasurable
    _ = ∫⁻ s in Ioi 0, ENNReal.ofReal (Real.exp (-s) * s ^ ((j + 1 - γ) - 1) /
          (j.factorial : ℝ)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
        have hs0 : (0 : ℝ) < s := hs
        have : ∀ x, H x s = ENNReal.ofReal (f s) *
            (if s ≤ x then ENNReal.ofReal (γ * x ^ (-γ - 1)) else 0) := by
          intro x; rw [hH]; by_cases h : s ≤ x <;> simp [h, mul_comm]
        simp only [this]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_tail γ hγ0 hs0,
          ← ENNReal.ofReal_mul (hf0 s hs0.le)]
        congr 1
        rw [hf, show (j : ℝ) + 1 - γ - 1 = (j : ℝ) + (-γ) by ring, Real.rpow_add hs0,
          Real.rpow_natCast]
        ring
    _ = ENNReal.ofReal (Real.Gamma (j + 1 - γ) / (j.factorial : ℝ)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal]
        · rw [integral_div, ← Real.Gamma_eq_integral (by linarith)]
        · exact (Real.GammaIntegral_convergent (by linarith)).div_const _
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
          have : (0 : ℝ) < s := hs
          positivity

end P2Aux

open P2Aux

private lemma gamma_sum (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, Real.Gamma (j + 1 - γ) / (j.factorial : ℝ) =
      Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, Nat.cast_one, Real.Gamma_one, mul_one]
      have h1 : (1 : ℝ) + 1 - γ = (1 - γ) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by linarith)]
      have : (1 - γ) ≠ 0 := by intro h; linarith
      field_simp
    · rw [Finset.sum_range_succ, ih h]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast h
      have hG : Real.Gamma ((k : ℝ)) * k = (k.factorial : ℝ) := by
        have := Real.Gamma_nat_eq_factorial k
        rw [Real.Gamma_add_one hk0.ne'] at this
        linarith
      have hGpos : 0 < Real.Gamma (k : ℝ) := Real.Gamma_pos_of_pos hk0
      have h2 : ((k + 1 : ℕ) : ℝ) + 1 - γ = ((k : ℝ) + 1 - γ) + 1 := by push_cast; ring
      have h3 : Real.Gamma ((k + 1 : ℕ) : ℝ) = k * Real.Gamma k := by
        push_cast; rw [Real.Gamma_add_one hk0.ne']
      rw [h2, Real.Gamma_add_one (by linarith), h3, ← hG]
      have : (1 - γ) ≠ 0 := by intro h; linarith
      field_simp
      push_cast
      ring

theorem solution (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in Ioi 0, ((k : ℝ) - ∑ m ∈ Finset.range k, ((k : ℝ) - m) *
        Real.exp (-(t ^ (-1 / γ))) * (t ^ (-1 / γ)) ^ m / (m.factorial : ℝ)) =
      Real.Gamma ((k : ℝ) + 1 - γ) / ((1 - γ) * Real.Gamma k) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => (k : ℝ) - ∑ m ∈ Finset.range k, ((k : ℝ) - m) *
      Real.exp (-x) * x ^ m / (m.factorial : ℝ) := ⟨_, rfl⟩
  have hLHS : (fun t : ℝ => (k : ℝ) - ∑ m ∈ Finset.range k, ((k : ℝ) - m) *
      Real.exp (-(t ^ (-1 / γ))) * (t ^ (-1 / γ)) ^ m / (m.factorial : ℝ)) =
      fun t => g (t ^ (-1 / γ)) := by rw [hg]
  rw [hLHS, ← integral_comp_rpow_Ioi (fun t => g (t ^ (-1 / γ))) (p := -γ) (by linarith)]
  -- `(x^{-γ})^{-1/γ} = x`
  have hsub : ∀ x ∈ Ioi (0 : ℝ), (|-γ| * x ^ (-γ - 1)) • g ((x ^ (-γ)) ^ (-1 / γ)) =
      ∑ j ∈ Finset.range k, γ * x ^ (-γ - 1) * (1 - Fj j x) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    rw [← Real.rpow_mul hx0.le, show -γ * (-1 / γ) = 1 by field_simp, Real.rpow_one,
      abs_neg, abs_of_pos hγ0, smul_eq_mul, hg]
    simp only
    rw [gk_eq, Finset.mul_sum]
  rw [setIntegral_congr_fun measurableSet_Ioi hsub]
  have hnn : ∀ j : ℕ, ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - Fj j x := by
    intro j x hx
    rw [one_sub_Fj]
    exact intervalIntegral.integral_nonneg hx (fun s hs => by
      have : 0 ≤ s := hs.1
      positivity)
  have hmeas : ∀ j : ℕ, Measurable (fun x : ℝ => γ * x ^ (-γ - 1) * (1 - Fj j x)) := by
    intro j
    have : Continuous (Fj j) := by unfold Fj; fun_prop
    exact (measurable_const.mul (measurable_id.pow_const _)).mul
      (measurable_const.sub this.measurable)
  have hpos : ∀ j : ℕ, 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun x : ℝ => γ * x ^ (-γ - 1) * (1 - Fj j x)) := by
    intro j
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
    have : (0 : ℝ) < x := hx
    have := hnn j x this.le
    show 0 ≤ γ * x ^ (-γ - 1) * (1 - Fj j x)
    positivity
  have hint : ∀ j : ℕ, IntegrableOn (fun x : ℝ => γ * x ^ (-γ - 1) * (1 - Fj j x)) (Ioi 0) := by
    intro j
    refine (lintegral_ofReal_ne_top_iff_integrable (hmeas j).aestronglyMeasurable (hpos j)).mp ?_
    rw [int_j γ hγ0 hγ1 j]
    exact ENNReal.ofReal_ne_top
  rw [integral_finsetSum _ (fun j _ => hint j)]
  have hval : ∀ j : ℕ, ∫ x in Ioi 0, γ * x ^ (-γ - 1) * (1 - Fj j x) =
      Real.Gamma (j + 1 - γ) / (j.factorial : ℝ) := by
    intro j
    rw [integral_eq_lintegral_of_nonneg_ae (hpos j) (hmeas j).aestronglyMeasurable,
      int_j γ hγ0 hγ1 j, ENNReal.toReal_ofReal]
    have : 0 < (j : ℝ) + 1 - γ := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
                                     linarith
    exact div_nonneg (Real.Gamma_pos_of_pos this).le (by positivity)
  simp_rw [hval]
  exact gamma_sum γ hγ0 hγ1 k hk
