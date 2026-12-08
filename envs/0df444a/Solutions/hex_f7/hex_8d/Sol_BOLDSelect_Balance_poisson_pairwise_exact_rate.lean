-- Prove2me | solution 1 for BOLDSelect.Balance.poisson_pairwise_exact_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:38:03.960329+00:00
-- url     : https://prove2.me/submissions/301f80c2-6ed5-469e-8599-739e241e9416

import Theorems.hex_c2.hex_56.Thm_BOLDSelect_Balance_pairwise_exact_rate_legendre
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma px_hasSum (r : ℝ≥0) (γ : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ))
      (Real.exp (-r) * Real.exp (r * Real.exp γ)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * Real.exp γ)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [mul_div_assoc] using h

lemma px_lintegral (r : ℝ≥0) (γ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (γ * x)) ∂((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (Real.exp γ - 1))) := by
  rw [lintegral_map (by fun_prop) (by fun_prop)]
  unfold poissonMeasure
  rw [lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  have hterm : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) *
      ENNReal.ofReal (Real.exp (γ * n)) =
      ENNReal.ofReal (Real.exp (-r) * (r * Real.exp γ) ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ) γ]
    ring
  simp only [smul_eq_mul] at hterm ⊢
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (px_hasSum r γ).summable,
    (px_hasSum r γ).tsum_eq, ← Real.exp_add]
  congr 2; ring

lemma px_int (r : ℝ≥0) (γ : ℝ) :
    Integrable (fun w => Real.exp (γ * id w)) ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) := by
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  simp only [id]
  rw [px_lintegral]; exact ENNReal.ofReal_lt_top

lemma px_cgf (r : ℝ≥0) :
    cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = fun γ => (r : ℝ) * (Real.exp γ - 1) := by
  funext γ
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[(poissonMeasure r).map (Nat.cast : ℕ → ℝ)]
      fun t => Real.exp (γ * id t) := Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  have h := ofReal_integral_eq_lintegral_ofReal (px_int r γ) hnn
  simp only [id] at h
  rw [px_lintegral] at h
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun t => (Real.exp_pos _).le)
    (Real.exp_pos _).le).mp h
  simp only [cgf, mgf, id]
  rw [h2, Real.log_exp]

lemma px_deriv (r : ℝ≥0) (γ : ℝ) :
    deriv (cgf id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) γ = (r : ℝ) * Real.exp γ := by
  rw [px_cgf r]
  have h := ((Real.hasDerivAt_exp γ).sub_const 1).const_mul (r : ℝ)
  exact h.deriv

lemma px_interior (r : ℝ≥0) :
    interior (integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))) = Set.univ := by
  have : integrableExpSet id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = Set.univ := by
    ext l; simp only [Set.mem_univ, iff_true]; exact px_int r l
  rw [this, interior_univ]

lemma px_nd (r : ℝ≥0) (hr : 0 < r) (c : ℝ) :
    (poissonMeasure r).map (Nat.cast : ℕ → ℝ) {c}ᶜ ≠ 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton c).compl]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) ≠ c := by
    by_cases h : c = 0
    · exact ⟨1, by rw [h]; norm_num⟩
    · exact ⟨0, by simpa [eq_comm] using h⟩
  have hsub : ({k} : Set ℕ) ⊆ (Nat.cast : ℕ → ℝ) ⁻¹' {c}ᶜ := by
    intro n hn; simp only [Set.mem_singleton_iff] at hn; subst hn; simpa using hk
  intro h0
  have := measure_mono_null hsub h0
  rw [poissonMeasure_singleton] at this
  have hpos : 0 < Real.exp (-r) * r ^ k / (k.factorial : ℝ) := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  exact (ENNReal.ofReal_pos.mpr hpos).ne' this

lemma px_tilt (lam u : ℝ) (hlam : 0 < lam) (hu : 0 < u) :
    deriv (cgf id ((poissonMeasure lam.toNNReal).map (Nat.cast : ℕ → ℝ))) (Real.log (u / lam)) = u := by
  rw [px_deriv, Real.coe_toNNReal _ hlam.le, Real.exp_log (div_pos hu hlam)]
  field_simp

lemma px_legendre (lam u : ℝ) (hlam : 0 < lam) (hu : 0 < u) :
    (BellWilliams2001.ThresholdPolicy.legendre
      (BellWilliams2001.ThresholdPolicy.logMGF
        ((poissonMeasure lam.toNNReal).map (Nat.cast : ℕ → ℝ)) id) u).toReal =
      u * Real.log (u / lam) - u + lam := by
  let Fam : Fin 1 → ℝ → Measure ℝ := fun _ θ =>
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ
  have h := rateI_poisson Fam (fun _ _ => rfl) 0 u lam hlam
  rw [if_pos hu] at h
  have hF : Fam 0 lam = (poissonMeasure lam.toNNReal).map (Nat.cast : ℕ → ℝ) := by
    simp only [Fam, if_pos hlam]
  unfold rateI at h
  rw [hF] at h
  rw [h, EReal.toReal_coe]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (lam₁ lam₂ : ℝ)
    (hlam₂ : 0 < lam₂) (hlam : lam₂ ≤ lam₁)
    (hFx : F x = (poissonMeasure lam₁.toNNReal).map (Nat.cast : ℕ → ℝ))
    (hFy : F y = (poissonMeasure lam₂.toNNReal).map (Nat.cast : ℕ → ℝ))
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (u : ℝ) (hu : 0 < u)
    (hroot : (α₁ + α₂) * Real.log u = α₁ * Real.log lam₁ + α₂ * Real.log lam₂)
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (u * Real.log (u / lam₁) - u + lam₁) +
          α₂ * (u * Real.log (u / lam₂) - u + lam₂) + η)))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (-(n * (α₁ * (u * Real.log (u / lam₁) - u + lam₁) +
          α₂ * (u * Real.log (u / lam₂) - u + lam₂) - η)))) := by
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le hlam₂ hlam
  have hbal : α₁ * Real.log (u / lam₁) + α₂ * Real.log (u / lam₂) = 0 := by
    rw [Real.log_div hu.ne' hlam₁.ne', Real.log_div hu.ne' hlam₂.ne']
    linarith
  have hl₂0 : 0 ≤ Real.log (u / lam₂) := by
    rw [Real.log_div hu.ne' hlam₂.ne', sub_nonneg]
    have hl : Real.log lam₂ ≤ Real.log lam₁ := Real.log_le_log hlam₂ hlam
    have : (α₁ + α₂) * Real.log lam₂ ≤ (α₁ + α₂) * Real.log u := by
      rw [hroot]; nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hr₁ : 0 < lam₁.toNNReal := Real.toNNReal_pos.mpr hlam₁
  have hr₂ : 0 < lam₂.toNNReal := Real.toNNReal_pos.mpr hlam₂
  have h := pairwise_exact_rate_legendre P F W hW x y hxy
    (by rw [hFx]; exact px_nd _ hr₁) (by rw [hFy]; exact px_nd _ hr₂)
    (Real.log (u / lam₁)) (Real.log (u / lam₂)) u
    (by rw [hFx, px_interior]; trivial) (by rw [hFy, px_interior]; trivial)
    (by rw [hFx]; exact px_tilt lam₁ u hlam₁ hu) (by rw [hFy]; exact px_tilt lam₂ u hlam₂ hu)
    α₁ α₂ hα₁ hα₂ hbal hl₂0 m₁ m₂ hm₁ hm₂ η hη
  rw [hFx, hFy, px_legendre lam₁ u hlam₁ hu, px_legendre lam₂ u hlam₂ hu] at h
  exact h


