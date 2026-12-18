-- Prove2me | solution 1 for ChaosAutobid.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:49:12.048613+00:00
-- url     : https://prove2.me/submissions/dd5b59c7-9003-4fd3-a910-378bd755b55b

import Mathlib

namespace ChaosAutobid.M35

open intervalIntegral

lemma integral_g (lam t : ℝ) (hlam : 0 < lam) :
    ∫ τ in (0:ℝ)..t, lam * Real.exp (lam * τ) = Real.exp (lam * t) - 1 := by
  have : ∀ x ∈ Set.uIcc (0:ℝ) t, HasDerivAt (fun τ => Real.exp (lam * τ)) (lam * Real.exp (lam * x)) x := by
    intro x _
    have := ((hasDerivAt_id x).const_mul lam).exp
    simpa [mul_comm] using this
  rw [integral_eq_sub_of_hasDerivAt this]
  · simp
  · apply Continuous.intervalIntegrable; fun_prop

lemma integral_gL (lam t L : ℝ) (hlam : 0 < lam) :
    ∫ τ in (0:ℝ)..t, lam * Real.exp (lam * τ) * (L * (t - τ)) =
      L * (Real.exp (lam * t) / lam - t - 1 / lam) := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) t, HasDerivAt
      (fun τ => L * (Real.exp (lam * τ) * (t - τ) + Real.exp (lam * τ) / lam))
      (lam * Real.exp (lam * x) * (L * (t - x))) x := by
    intro x _
    have he : HasDerivAt (fun τ => Real.exp (lam * τ)) (Real.exp (lam * x) * lam) x := by
      have := ((hasDerivAt_id x).const_mul lam).exp
      simpa using this
    have h3 := ((he.fun_mul ((hasDerivAt_id' x).const_sub t)).add (he.div_const lam)).const_mul L
    refine h3.congr_deriv ?_
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hd]
  · simp; field_simp; ring
  · apply Continuous.intervalIntegrable; fun_prop

/-- the core estimate with the initialization `3 - m 0` -/
lemma core (L lam : ℝ) (hL : 0 < L) (hlam : 0 < lam) (m : ℝ → ℝ)
    (hlip : ∀ s t, 0 ≤ s → 0 ≤ t → |m s - m t| ≤ L * |s - t|) (t : ℝ) (ht : 0 ≤ t) :
    |(Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
        Real.exp (-lam * t) * (3 - m 0)) - (3 - m t)| ≤ L / lam := by
  have hcont : ContinuousOn m (Set.Icc 0 t) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro e he
    refine ⟨e / L, by positivity, fun y hy hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    calc |m y - m x| ≤ L * |y - x| := hlip y x hy.1 hx.1
      _ < L * (e / L) := by gcongr
      _ = e := by field_simp
  have hsplit : (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) =
      (3 - m t) * (Real.exp (lam * t) - 1) +
        ∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (m t - m τ) := by
    have hfun : (fun τ => lam * Real.exp (lam * τ) * (3 - m τ)) =
        fun τ => (3 - m t) * (lam * Real.exp (lam * τ)) + lam * Real.exp (lam * τ) * (m t - m τ) := by
      funext τ; ring
    rw [hfun, integral_add, integral_const_mul, integral_g lam t hlam]
    · apply Continuous.intervalIntegrable; fun_prop
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht]
      exact ((by fun_prop : Continuous fun τ => lam * Real.exp (lam * τ)).continuousOn).mul
        (continuousOn_const.sub hcont)
  have hbound : |∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (m t - m τ)| ≤
      L * (Real.exp (lam * t) / lam - t - 1 / lam) := by
    rw [← integral_gL lam t L hlam]
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) ht
      (f := fun τ => lam * Real.exp (lam * τ) * (m t - m τ))
      (g := fun τ => lam * Real.exp (lam * τ) * (L * (t - τ)))
      (Filter.Eventually.of_forall fun τ hτ => by
        simp only [Real.norm_eq_abs, abs_mul]
        have h1 : |lam| = lam := abs_of_pos hlam
        rw [h1, Real.abs_exp]
        have h2 := hlip t τ ht hτ.1.le
        rw [abs_of_nonneg (by linarith [hτ.2] : (0:ℝ) ≤ t - τ)] at h2
        gcongr)
      (by apply Continuous.intervalIntegrable; fun_prop)
    simpa [Real.norm_eq_abs] using this
  rw [hsplit]
  have he : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hm0 : |m t - m 0| ≤ L * t := by
    have := hlip t 0 ht le_rfl; simpa [abs_of_nonneg ht] using this
  set I := ∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (m t - m τ)
  have hE : Real.exp (-lam * t) * ((3 - m t) * (Real.exp (lam * t) - 1) + I) +
      Real.exp (-lam * t) * (3 - m 0) - (3 - m t) =
      Real.exp (-lam * t) * I + Real.exp (-lam * t) * (m t - m 0) := by
    linear_combination (3 - m t) * he
  rw [hE]
  have hepos : 0 < Real.exp (-lam * t) := Real.exp_pos _
  calc |Real.exp (-lam * t) * I + Real.exp (-lam * t) * (m t - m 0)|
      ≤ Real.exp (-lam * t) * |I| + Real.exp (-lam * t) * |m t - m 0| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos hepos]
    _ ≤ Real.exp (-lam * t) * (L * (Real.exp (lam * t) / lam - t - 1 / lam)) +
          Real.exp (-lam * t) * (L * t) := by gcongr
    _ = L / lam - L * Real.exp (-lam * t) / lam := by
        have : Real.exp (-lam * t) * (L * (Real.exp (lam * t) / lam - t - 1 / lam)) +
            Real.exp (-lam * t) * (L * t) =
            L / lam * (Real.exp (-lam * t) * Real.exp (lam * t)) - L * Real.exp (-lam * t) / lam := by
          field_simp; ring
        rw [this, he]; ring
    _ ≤ L / lam := by
        have : 0 ≤ L * Real.exp (-lam * t) / lam := by positivity
        linarith

end ChaosAutobid.M35

open ChaosAutobid.M35 in
theorem solution (L : ℝ) (hL : 0 < L) :
    ∃ C lam₀ : ℝ, 0 < C ∧ 1 ≤ lam₀ ∧ ∀ lam : ℝ, lam₀ ≤ lam →
      ∀ m : ℝ → ℝ, (∀ t, 0 ≤ t → m t ∈ Set.Icc (1.1 : ℝ) 1.9) →
        (∀ s t, 0 ≤ s → 0 ≤ t → |m s - m t| ≤ L * |s - t|) →
        (∀ t, 0 ≤ t →
          |(Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
              Real.exp (-lam * t) * (3 - m 0)) - (3 - m t)| ≤ C * Real.log lam / lam) ∧
        ∀ mbar₀ : ℝ, ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ t, T ≤ t → 0 ≤ t →
          |(Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
              Real.exp (-lam * t) * mbar₀) - (3 - m t)| ≤ C * Real.log lam / lam + δ := by
  refine ⟨L, 3, hL, by norm_num, fun lam hlam m _ hlip => ?_⟩
  have hlam0 : 0 < lam := by linarith
  have hlog : 1 ≤ Real.log lam := by
    rw [Real.le_log_iff_exp_le hlam0]
    have := Real.exp_one_lt_d9
    linarith
  have hLl : L / lam ≤ L * Real.log lam / lam := by
    rw [div_le_div_iff_of_pos_right hlam0]; nlinarith
  have hmain : ∀ t, 0 ≤ t →
      |(Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
          Real.exp (-lam * t) * (3 - m 0)) - (3 - m t)| ≤ L * Real.log lam / lam :=
    fun t ht => (core L lam hL hlam0 m hlip t ht).trans hLl
  refine ⟨hmain, fun mbar₀ δ hδ => ?_⟩
  set D := |mbar₀ - (3 - m 0)|
  -- choose T with exp(-lam T) * D ≤ δ
  obtain ⟨T, hT⟩ : ∃ T : ℝ, Real.exp (-lam * T) * D ≤ δ := by
    have htend : Filter.Tendsto (fun T : ℝ => Real.exp (-lam * T) * D) Filter.atTop (nhds (0 * D)) := by
      apply Filter.Tendsto.mul_const
      apply Real.tendsto_exp_atBot.comp
      exact Filter.tendsto_id.const_mul_atTop_of_neg (by linarith)
    rw [zero_mul] at htend
    exact (htend.eventually (ge_mem_nhds hδ)).exists
  refine ⟨T, fun t hTt ht => ?_⟩
  have hdec : Real.exp (-lam * t) * D ≤ δ := by
    exact le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg _)) hT
  have := hmain t ht
  have hsum : (Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
          Real.exp (-lam * t) * mbar₀) - (3 - m t) =
      ((Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, lam * Real.exp (lam * τ) * (3 - m τ)) +
          Real.exp (-lam * t) * (3 - m 0)) - (3 - m t)) +
          Real.exp (-lam * t) * (mbar₀ - (3 - m 0)) := by ring
  rw [hsum]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  linarith
