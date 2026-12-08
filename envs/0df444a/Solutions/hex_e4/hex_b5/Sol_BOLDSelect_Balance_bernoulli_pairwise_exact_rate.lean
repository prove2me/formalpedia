-- Prove2me | solution 1 for BOLDSelect.Balance.bernoulli_pairwise_exact_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T13:32:20.359085+00:00
-- url     : https://prove2.me/submissions/19b22924-24aa-4e79-8a4c-4b15dd17011b

import Theorems.hex_c2.hex_56.Thm_BOLDSelect_Balance_pairwise_exact_rate_legendre
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

/-- The Bernoulli law `(1-p) δ₀ + p δ₁`. -/
noncomputable abbrev bxB (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ)

lemma bx_int (p : ℝ) (l : ℝ) : Integrable (fun w => Real.exp (l * id w)) (bxB p) := by
  refine Integrable.add_measure ?_ ?_
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma bx_cgf (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    cgf id (bxB p) = fun l => Real.log (1 - p + p * Real.exp l) := by
  funext l
  simp only [cgf, mgf]
  rw [integral_add_measure (by simpa using ((bx_int p l).left_of_add_measure))
    (by simpa using ((bx_int p l).right_of_add_measure)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [id, mul_zero, Real.exp_zero, mul_one, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith [hp.2]), ENNReal.toReal_ofReal hp.1]

lemma bx_deriv (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (l : ℝ) :
    deriv (cgf id (bxB p)) l = p * Real.exp l / (1 - p + p * Real.exp l) := by
  rw [bx_cgf p hp]
  have hZ : 0 < 1 - p + p * Real.exp l := by
    rcases lt_or_eq_of_le hp.2 with h | h
    · have := Real.exp_pos l; nlinarith
    · subst h; simp [Real.exp_pos]
  have h := (((Real.hasDerivAt_exp l).const_mul p).const_add (1 - p)).log hZ.ne'
  rw [h.deriv]

lemma bx_nd (p : ℝ) (hp : 0 < p ∧ p < 1) (c : ℝ) : bxB p {c}ᶜ ≠ 0 := by
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, ne_eq, add_eq_zero, not_and_or]
  by_cases hc : c = 0
  · right
    subst hc
    rw [Measure.dirac_apply_of_mem (by simp)]
    simp [hp.1]
  · left
    rw [Measure.dirac_apply_of_mem (by simpa [eq_comm] using hc)]
    simp; linarith [hp.2]

lemma bx_interior (p : ℝ) : interior (integrableExpSet id (bxB p)) = Set.univ := by
  have : integrableExpSet id (bxB p) = Set.univ := by
    ext l; simp only [Set.mem_univ, iff_true]; exact bx_int p l
  rw [this, interior_univ]

lemma bx_tilt (p u : ℝ) (hp : 0 < p ∧ p < 1) (hu : 0 < u ∧ u < 1) :
    deriv (cgf id (bxB p)) (Real.log (u / (1 - u)) - Real.log (p / (1 - p))) = u := by
  rw [bx_deriv p ⟨hp.1.le, hp.2.le⟩]
  have h1 : 0 < u / (1 - u) := div_pos hu.1 (by linarith [hu.2])
  have h2 : 0 < p / (1 - p) := div_pos hp.1 (by linarith [hp.2])
  rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
  have hu1 : (1 - u) ≠ 0 := by linarith [hu.2]
  have hp1 : (1 - p) ≠ 0 := by linarith [hp.2]
  have hp0 : p ≠ 0 := hp.1.ne'
  field_simp
  ring

lemma bx_legendre (p u : ℝ) (hp : 0 < p ∧ p < 1) (hu : 0 < u ∧ u < 1) :
    (BellWilliams2001.ThresholdPolicy.legendre
      (BellWilliams2001.ThresholdPolicy.logMGF (bxB p) id) u).toReal =
      u * Real.log (u / p) + (1 - u) * Real.log ((1 - u) / (1 - p)) := by
  let Fam : Fin 1 → ℝ → Measure ℝ := fun _ θ =>
    ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ)
  have h := rateI_bernoulli Fam (fun _ _ => rfl) 0 u p hu hp
  have hc : max 0 (min 1 p) = p := by
    rw [min_eq_right hp.2.le, max_eq_right hp.1.le]
  have hF : Fam 0 p = bxB p := by simp only [Fam, hc]
  unfold rateI at h
  rw [hF] at h
  rw [h, EReal.toReal_coe]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (p q : ℝ)
    (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) (hqp : q ≤ p)
    (hFx : F x = ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal p • Measure.dirac (1 : ℝ))
    (hFy : F y = ENNReal.ofReal (1 - q) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal q • Measure.dirac (1 : ℝ))
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (u : ℝ) (hu : 0 < u ∧ u < 1)
    (hroot : (α₁ + α₂) * Real.log (u / (1 - u)) =
      α₁ * Real.log (p / (1 - p)) + α₂ * Real.log (q / (1 - q)))
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (u * Real.log (u / p) +
          (1 - u) * Real.log ((1 - u) / (1 - p))) + α₂ * (u * Real.log (u / q) +
          (1 - u) * Real.log ((1 - u) / (1 - q))) + η)))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (-(n * (α₁ * (u * Real.log (u / p) +
          (1 - u) * Real.log ((1 - u) / (1 - p))) + α₂ * (u * Real.log (u / q) +
          (1 - u) * Real.log ((1 - u) / (1 - q))) - η)))) := by
  set l₁ := Real.log (u / (1 - u)) - Real.log (p / (1 - p)) with hl₁
  set l₂ := Real.log (u / (1 - u)) - Real.log (q / (1 - q)) with hl₂
  have hbal : α₁ * l₁ + α₂ * l₂ = 0 := by rw [hl₁, hl₂]; linarith
  have hlogit : Real.log (q / (1 - q)) ≤ Real.log (p / (1 - p)) := by
    apply Real.log_le_log (div_pos hq.1 (by linarith [hq.2]))
    rw [div_le_div_iff₀ (by linarith [hq.2]) (by linarith [hp.2])]
    nlinarith
  have hl₂0 : 0 ≤ l₂ := by
    rw [hl₂, sub_nonneg]
    have : (α₁ + α₂) * Real.log (q / (1 - q)) ≤ (α₁ + α₂) * Real.log (u / (1 - u)) := by
      rw [hroot]; nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h := pairwise_exact_rate_legendre P F W hW x y hxy
    (by rw [hFx]; exact bx_nd p hp) (by rw [hFy]; exact bx_nd q hq) l₁ l₂ u
    (by rw [hFx, bx_interior]; trivial) (by rw [hFy, bx_interior]; trivial)
    (by rw [hFx]; exact bx_tilt p u hp hu) (by rw [hFy]; exact bx_tilt q u hq hu)
    α₁ α₂ hα₁ hα₂ hbal hl₂0 m₁ m₂ hm₁ hm₂ η hη
  rw [hFx, hFy, bx_legendre p u hp hu, bx_legendre q u hq hu] at h
  exact h


