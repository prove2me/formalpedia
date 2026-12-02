-- Prove2me | solution 1 for GMCPBandit.Regret.random_sample_gradient_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:26:21.928542+00:00
-- url     : https://prove2.me/submissions/eb8fd982-74f3-43e8-b2ec-e38da4d343f9

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_ba.hex_58.Thm_GMCPBandit_Regret_random_sample_concentration
import Theorems.hex_22.hex_91.Thm_GMCPBandit_Regret_glm_score_mean_zero
import Theorems.hex_ec.hex_06.Thm_GMCPBandit_Regret_measurable_deriv_param

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma rsg_abs_dot_le {d : ℕ} (x v : Fin d → ℝ) (xmax : ℝ) (hx : ∀ j, |x j| ≤ xmax) :
    |x ⬝ᵥ v| ≤ xmax * l1 v := by
  unfold dotProduct l1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hx j) (abs_nonneg _)

/-- `f` modified to `0` off the support interval. -/
private noncomputable def rsgPhi (g : ℝ → ℝ → ℝ) (Rmax : ℝ) (r η : ℝ) : ℝ :=
  by classical exact if r ∈ Set.Icc (-Rmax) Rmax then negLogDens g r η else 0

private lemma rsg_measurable_phi (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax : ℝ) (hglm : IsGLMFamily ν g Rmax) :
    Measurable (Function.uncurry (rsgPhi g Rmax)) := by
  classical
  unfold rsgPhi
  refine Measurable.ite (measurableSet_Icc.preimage measurable_fst) ?_ measurable_const
  exact (Real.measurable_log.comp hglm.measurable_g).neg

private lemma rsg_phi_eq (g : ℝ → ℝ → ℝ) (Rmax r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) :
    rsgPhi g Rmax r = fun η => negLogDens g r η := by
  funext η; simp [rsgPhi, hr]

private lemma rsg_phi_off (g : ℝ → ℝ → ℝ) (Rmax r : ℝ) (hr : r ∉ Set.Icc (-Rmax) Rmax) :
    rsgPhi g Rmax r = fun _ => 0 := by
  funext η; simp [rsgPhi, hr]

private lemma rsg_measurable_d1 (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax b xmax σ σ2 σ3 : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hA5 : A5 g Rmax b xmax σ σ2 σ3) :
    Measurable (fun p : ℝ × ℝ => deriv (rsgPhi g Rmax p.1) p.2) := by
  refine measurable_deriv_param (rsgPhi g Rmax) (rsg_measurable_phi ν g Rmax hglm) ?_
  intro r
  by_cases hr : r ∈ Set.Icc (-Rmax) Rmax
  · rw [rsg_phi_eq g Rmax r hr]
    exact ((hA5.2.2.2 r hr).1).differentiable (by simp)
  · rw [rsg_phi_off g Rmax r hr]; exact differentiable_const _

private lemma rsg_measurable_d2 (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (Rmax b xmax σ σ2 σ3 : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hA5 : A5 g Rmax b xmax σ σ2 σ3) :
    Measurable (fun p : ℝ × ℝ => deriv (fun η => deriv (rsgPhi g Rmax p.1) η) p.2) := by
  refine measurable_deriv_param (fun r η => deriv (rsgPhi g Rmax r) η)
    (rsg_measurable_d1 ν g Rmax b xmax σ σ2 σ3 hglm hA5) ?_
  intro r
  by_cases hr : r ∈ Set.Icc (-Rmax) Rmax
  · rw [rsg_phi_eq g Rmax r hr]
    have h := (hA5.2.2.2 r hr).1
    have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (deriv (fun η => negLogDens g r η)) := by
      have := h.iterate_deriv 1
      simpa using this
    exact this.differentiable (by simp)
  · rw [rsg_phi_off g Rmax r hr]; simp

private lemma rsg_d1_eq (g : ℝ → ℝ → ℝ) (Rmax r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (η : ℝ) :
    deriv (rsgPhi g Rmax r) η = deriv (fun η => negLogDens g r η) η := by
  rw [rsg_phi_eq g Rmax r hr]

private lemma rsg_d2_eq (g : ℝ → ℝ → ℝ) (Rmax r : ℝ) (hr : r ∈ Set.Icc (-Rmax) Rmax) (η : ℝ) :
    deriv (fun η => deriv (rsgPhi g Rmax r) η) η =
      iteratedDeriv 2 (fun η => negLogDens g r η) η := by
  rw [rsg_phi_eq g Rmax r hr, iteratedDeriv_succ, iteratedDeriv_one]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b σ σ2 σ3 : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (k : Fin K) (t0 : ℝ) (ht0 : 0 < t0) (T : ℕ) (m : ℝ)
    (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ m) (τ : ℝ) (hτ : 0 < τ)
    (hτm : τ ≤ 4 * m * (σ * xmax)) (j : Fin d) :
    P.real {ω | τ ≤ |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω j|} ≤
      2 * Real.exp (-(τ ^ 2 / (16 * m * (σ * xmax) ^ 2))) := by
  classical
  obtain ⟨hxmax, -, -, -, hb, hdom, -, -, hl1⟩ := hA1
  have hσ : 0 < σ := hA5.1
  set φ : (Fin d → ℝ) × ℝ → ℝ := fun p =>
    (if p.1 ∈ 𝒳 then 1 else 0) * deriv (rsgPhi g Rmax p.2) (p.1 ⬝ᵥ β k) * p.1 j with hφdef
  have hφm : Measurable φ := by
    refine Measurable.mul (Measurable.mul ?_ ?_) ?_
    · exact Measurable.ite (measurable_fst hprim.measurableSet_domain) measurable_const
        measurable_const
    · exact (rsg_measurable_d1 ν g Rmax b xmax σ σ2 σ3 hglm hA5).comp
        (measurable_snd.prodMk ((continuous_fst.dotProduct continuous_const).measurable))
    · exact (measurable_pi_apply j).comp measurable_fst
  have hB : 0 < b * xmax := mul_pos hb hxmax
  have hdot : ∀ x ∈ 𝒳, |x ⬝ᵥ β k| ≤ b * xmax := fun x hx => by
    have := rsg_abs_dot_le x (β k) xmax (hdom x hx)
    nlinarith [hl1 k, hxmax]
  have hφbd : ∀ p, |φ p| ≤ σ * xmax := by
    intro p
    by_cases hx : p.1 ∈ 𝒳
    · simp only [hφdef, hx, if_true, one_mul, abs_mul]
      refine mul_le_mul ?_ (hdom p.1 hx j) (abs_nonneg _) hσ.le
      by_cases hr : p.2 ∈ Set.Icc (-Rmax) Rmax
      · rw [rsg_d1_eq g Rmax p.2 hr]
        exact ((hA5.2.2.2 p.2 hr).2.2 _ (hdot p.1 hx)).1
      · rw [rsg_phi_off g Rmax p.2 hr]; simp [hσ.le]
    · simp [hφdef, hx]; positivity
  have hmean : ∫ x, (∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    show ∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν = 0
    by_cases hx : x ∈ 𝒳
    · have hae : ∀ᵐ r ∂ν, φ (x, r) * g r (x ⬝ᵥ β k) =
          x j * (deriv (fun η => negLogDens g r η) (x ⬝ᵥ β k) * g r (x ⬝ᵥ β k)) := by
        have : ∀ᵐ r ∂ν, r ∈ Set.Icc (-Rmax) Rmax := mem_ae_iff.mpr hglm.concentrated
        filter_upwards [this] with r hr
        simp only [hφdef, hx, if_true, one_mul, rsg_d1_eq g Rmax r hr]
        ring
      rw [integral_congr_ae hae, integral_const_mul,
        glm_score_mean_zero ν g Rmax hglm (b * xmax) σ hB
          (fun r hr => ⟨(hA5.2.2.2 r hr).1, fun η hη => ((hA5.2.2.2 r hr).2.2 η hη).1⟩)
          _ (hdot x hx), mul_zero]
    · simp [hφdef, hx]
  have hσx : 0 < σ * xmax := mul_pos hσ hxmax
  have key := random_sample_concentration P 𝒳 PX ν g β Rmax X R V A hglm hprim k t0 ht0 φ hφm
    (σ * xmax) hσx hφbd T m hm τ hτ hτm
  rw [hmean] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, sub_zero]
  have : ∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T, φ (X s ω, R s ω k) =
      ∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        deriv (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ β k) * X s ω j := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs1 : 1 ≤ s := by
      unfold randomSet at hs; simp only [Finset.mem_filter, Finset.mem_Icc] at hs; exact hs.1.1
    have hx : X s ω ∈ 𝒳 := hprim.mem_domain s hs1 ω
    have hr : R s ω k ∈ Set.Icc (-Rmax) Rmax := abs_le.mp (hprim.reward_bounded s hs1 ω k)
    simp only [hφdef, hx, if_true, one_mul, rsg_d1_eq g Rmax _ hr]
  rw [this]

