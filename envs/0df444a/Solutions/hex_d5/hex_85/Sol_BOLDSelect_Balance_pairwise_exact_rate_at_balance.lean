-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_exact_rate_at_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T12:59:10.733856+00:00
-- url     : https://prove2.me/submissions/dba8d5e6-d3b1-49c0-9a1c-6d8e5b3b4691

import Theorems.hex_b3.hex_b9.Thm_BOLDSelect_Balance_pairwise_ldp_upper_bound
import Theorems.hex_4c.hex_8a.Thm_BOLDSelect_Balance_pairwise_ldp_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma ex1_logMGF_toReal (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) :
    (BellWilliams2001.ThresholdPolicy.logMGF F id l).toReal = cgf id F l := by
  have hint : Integrable (fun w => Real.exp (l * w)) F := by
    have h := interior_subset (s := integrableExpSet id F) hl
    exact h
  have hc0 : 0 < ∫ w, Real.exp (l * w) ∂F := integral_exp_pos hint
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[F] fun t => Real.exp (l * id t) :=
    Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  show (ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (l * ω)) ∂F)).toReal = _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.log_ofReal_of_pos hc0,
    EReal.toReal_coe]
  simp [cgf, mgf]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (l₁ l₂ : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y)))
    (hsx : StrictMonoOn (deriv (cgf id (F x))) (interior (integrableExpSet id (F x))))
    (hsy : StrictMonoOn (deriv (cgf id (F y))) (interior (integrableExpSet id (F y))))
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hmatch : deriv (cgf id (F x)) l₁ = deriv (cgf id (F y)) l₂)
    (hbal : α₁ * l₁ + α₂ * l₂ = 0) (hl₂0 : 0 ≤ l₂)
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (n * (α₁ * cgf id (F x) l₁ + α₂ * cgf id (F y) l₂ - η))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (n * (α₁ * cgf id (F x) l₁ + α₂ * cgf id (F y) l₂ + η))) := by
  have hF : ∀ z, IsProbabilityMeasure (F z) := fun z => by
    rw [← hW.law z 0]; exact Measure.isProbabilityMeasure_map (hW.meas z 0).aemeasurable
  set Dx := deriv (cgf id (F x)) with hDx
  set Dy := deriv (cgf id (F y)) with hDy
  set Cx := cgf id (F x) with hCx
  set Cy := cgf id (F y) with hCy
  set K := α₁ * Cx l₁ + α₂ * Cy l₂ with hK
  -- upper bound
  have hup : ∀ᶠ n : ℕ in atTop,
      P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
        ENNReal.ofReal (Real.exp (n * (K + η))) := by
    have e1 : -(α₂ * l₂) / α₁ = l₁ := by field_simp; linarith
    have e2 : α₂ * l₂ / α₂ = l₂ := by field_simp
    have h := pairwise_ldp_upper_bound P F hF W hW x y hxy m₁ m₂ α₁ α₂ hα₁ hα₂ hm₁ hm₂
      (α₂ * l₂) (mul_nonneg hα₂.le hl₂0) (by rw [e1]; exact hl₁) (by rw [e2]; exact hl₂) η hη
    rw [e1, e2, ex1_logMGF_toReal (F x) l₁ hl₁, ex1_logMGF_toReal (F y) l₂ hl₂] at h
    filter_upwards [h] with n hn
    exact hn
  -- lower bound: perturb the tilts
  have cDx : ContinuousAt Dx l₁ := (analyticAt_cgf hl₁).deriv.continuousAt
  have cDy : ContinuousAt Dy l₂ := (analyticAt_cgf hl₂).deriv.continuousAt
  have cCx : ContinuousAt Cx l₁ := (analyticAt_cgf hl₁).continuousAt
  have cCy : ContinuousAt Cy l₂ := (analyticAt_cgf hl₂).continuousAt
  have c1 : ContinuousAt (fun t : ℝ => l₁ - t) 0 := by fun_prop
  have c2 : ContinuousAt (fun t : ℝ => l₂ + t) 0 := by fun_prop
  have hDx' : ContinuousAt (fun t : ℝ => Dx (l₁ - t)) 0 := cDx.comp_of_eq c1 (by simp)
  have hDy' : ContinuousAt (fun t : ℝ => Dy (l₂ + t)) 0 := cDy.comp_of_eq c2 (by simp)
  have hCx' : ContinuousAt (fun t : ℝ => Cx (l₁ - t)) 0 := cCx.comp_of_eq c1 (by simp)
  have hCy' : ContinuousAt (fun t : ℝ => Cy (l₂ + t)) 0 := cCy.comp_of_eq c2 (by simp)
  set g : ℝ → ℝ := fun t =>
    α₁ * ((l₁ - t) * Dx (l₁ - t) - Cx (l₁ - t) +
        |l₁ - t| * ((Dy (l₂ + t) - Dx (l₁ - t)) / 2)) +
      α₂ * ((l₂ + t) * Dy (l₂ + t) - Cy (l₂ + t) +
        |l₂ + t| * ((Dy (l₂ + t) - Dx (l₁ - t)) / 2)) with hg
  have cg : ContinuousAt g 0 := by
    have ca1 : ContinuousAt (fun t : ℝ => |l₁ - t|) 0 := continuous_abs.continuousAt.comp c1
    have ca2 : ContinuousAt (fun t : ℝ => |l₂ + t|) 0 := continuous_abs.continuousAt.comp c2
    exact ((continuousAt_const.mul (((c1.mul hDx').sub hCx').add
      (ca1.mul ((hDy'.sub hDx').div_const 2)))).add
      (continuousAt_const.mul (((c2.mul hDy').sub hCy').add
      (ca2.mul ((hDy'.sub hDx').div_const 2)))))
  have g0 : g 0 = -K := by
    simp only [hg, sub_zero, add_zero, hK]
    rw [← hmatch, sub_self, zero_div, mul_zero, mul_zero, add_zero, add_zero]
    have : α₁ * (l₁ * Dx l₁) + α₂ * (l₂ * Dx l₁) = (α₁ * l₁ + α₂ * l₂) * Dx l₁ := by ring
    linear_combination (Dx l₁) * hbal
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < -K + η / 2 := by
    have := (cg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
    rw [g0] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), l₁ - t ∈ interior (integrableExpSet id (F x)) :=
    nhdsWithin_le_nhds (c1.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hl₁))
  have hev3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), l₂ + t ∈ interior (integrableExpSet id (F y)) :=
    nhdsWithin_le_nhds (c2.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hl₂))
  obtain ⟨t, ⟨⟨hgt, ha⟩, hb⟩, ht⟩ := ((hev1.and hev2).and hev3 |>.and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht
  have hva : Dx (l₁ - t) < Dx l₁ := hsx ha hl₁ (by linarith)
  have hvb : Dy l₂ < Dy (l₂ + t) := hsy hl₂ hb (by linarith)
  set δ := (Dy (l₂ + t) - Dx (l₁ - t)) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith [hmatch]
  have hv : Dx (l₁ - t) + 2 * δ ≤ Dy (l₂ + t) := by rw [hδ]; linarith
  have hlow := pairwise_ldp_lower_bound P F W hW x y hxy (l₁ - t) (l₂ + t) ha hb δ hδ0 hv
    m₁ m₂ α₁ α₂ hα₁ hα₂ hm₁ hm₂ (η / 2) (by linarith)
  filter_upwards [hup, hlow] with n hn1 hn2
  refine ⟨le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) hn2, hn1⟩
  have hgt' : g t = α₁ * ((l₁ - t) * Dx (l₁ - t) - Cx (l₁ - t) + |l₁ - t| * δ) +
      α₂ * ((l₂ + t) * Dy (l₂ + t) - Cy (l₂ + t) + |l₂ + t| * δ) := rfl
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : K - η ≤ -(g t + η / 2) := by linarith
  rw [hgt'] at this
  nlinarith [mul_le_mul_of_nonneg_left this hn0]


