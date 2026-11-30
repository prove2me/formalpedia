-- Prove2me | solution 1 for PolyakJuditsky.Averaging.linear_sa_asymptotic_normality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:14:46.248506+00:00
-- url     : https://prove2.me/submissions/2e514ff6-4d27-415d-9e19-e3421d2cc6b7

import Theorems.hex_c1.hex_85.Thm_PolyakJuditsky_Averaging_lemma2_representation
import Theorems.hex_05.hex_72.Thm_PolyakJuditsky_Averaging_noise_sum_clt
import Theorems.hex_7b.hex_94.Thm_PolyakJuditsky_Averaging_weighted_noise_negligible
open MeasureTheory ProbabilityTheory Filter Topology
namespace PJM3Aux
open PolyakJuditsky.Averaging
theorem detIterate_gamma_congr {N : ℕ} (x₀ : EuclideanSpace ℝ (Fin N)) (γ γ' : ℕ → ℝ)
    (hγ : ∀ t, 1 ≤ t → γ' t = γ t)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ : ℕ → EuclideanSpace ℝ (Fin N)) : ∀ t, detIterate x₀ γ' R ξ t = detIterate x₀ γ R ξ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show detIterate x₀ γ' R ξ t - γ' (t + 1) • (R (detIterate x₀ γ' R ξ t) + ξ (t + 1)) =
      detIterate x₀ γ R ξ t - γ (t + 1) • (R (detIterate x₀ γ R ξ t) + ξ (t + 1))
    rw [ih, hγ (t + 1) (by omega)]
theorem detIterate_linear_shift {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (b x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ) (hxstar : matApply A xstar = b)
    (ξ : ℕ → EuclideanSpace ℝ (Fin N)) :
    ∀ t, detIterate x₀ γ (fun x => matApply A x - b) ξ t - xstar
      = detIterate (x₀ - xstar) γ (matApply A) ξ t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show (detIterate x₀ γ (fun x => matApply A x - b) ξ t - γ (t + 1) •
        (matApply A (detIterate x₀ γ (fun x => matApply A x - b) ξ t) - b + ξ (t + 1))) - xstar =
      detIterate (x₀ - xstar) γ (matApply A) ξ t - γ (t + 1) •
        (matApply A (detIterate (x₀ - xstar) γ (matApply A) ξ t) + ξ (t + 1))
    rw [← ih, ← hxstar]
    have hm : matApply A (detIterate x₀ γ (fun x => matApply A x - matApply A xstar) ξ t - xstar)
        = matApply A (detIterate x₀ γ (fun x => matApply A x - matApply A xstar) ξ t)
          - matApply A xstar := by
      unfold matApply; exact map_sub _ _ _
    rw [hm]; abel
theorem matApply_norm_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖matApply M v‖ ≤ matNorm M * ‖v‖ := by
  unfold matApply matNorm
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm v
theorem detIterate_measurable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (x₀ : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hR : Continuous R)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (hξ : ∀ t, Measurable (ξ t)) :
    ∀ t, Measurable (saIterate x₀ γ R ξ t) := by
  intro t
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h : saIterate x₀ γ R ξ (t + 1) =
        fun ω => saIterate x₀ γ R ξ t ω - γ (t + 1) • (R (saIterate x₀ γ R ξ t ω) + ξ (t + 1) ω) := by
      funext ω; rfl
    rw [h]
    have h1 : Measurable fun ω => R (saIterate x₀ γ R ξ t ω) + ξ (t + 1) ω :=
      (hR.measurable.comp ih).add (hξ (t + 1))
    exact ih.sub (h1.const_smul (γ (t + 1)))
theorem saAverage_measurable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (x₀ : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hR : Continuous R)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) :
    Measurable (saAverage x₀ γ R ξ t) := by
  have h : saAverage x₀ γ R ξ t = fun ω => (t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, saIterate x₀ γ R ξ i ω := by
    funext ω; rfl
  rw [h]
  have h1 : Measurable fun ω => ∑ i ∈ Finset.range t, saIterate x₀ γ R ξ i ω :=
    Finset.measurable_fun_sum _ (fun i _ => detIterate_measurable x₀ γ R hR ξ hξ i)
  exact h1.const_smul ((t : ℝ)⁻¹)
theorem sum_matApply_measurable {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (hξ : ∀ t, Measurable (ξ t))
    (W : ℕ → Matrix (Fin N) (Fin N) ℝ) (s : Finset ℕ) (c : ℝ) :
    Measurable (fun ω => c • ∑ j ∈ s, matApply (W j) (ξ j ω)) := by
  have h1 : Measurable fun ω => ∑ j ∈ s, matApply (W j) (ξ j ω) := by
    refine Finset.measurable_fun_sum _ (fun j _ => ?_)
    have hc : Continuous (matApply (W j)) := by
      unfold matApply; exact (Matrix.toEuclideanLin (W j)).continuous_of_finiteDimensional
    exact hc.measurable.comp (hξ j)
  exact h1.const_smul c
end PJM3Aux
open PolyakJuditsky.Averaging PJM3Aux in
theorem solution {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (A : Matrix (Fin N) (Fin N) ℝ) (b x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ)
    (hA : EigenRePos A) (hγ : StepCondition4 γ) (hξ : LinearNoiseAssumptions P ℱ ξ S)
    (hxstar : matApply A xstar = b) :
    TendstoInDistribution
      (fun (t : ℕ) (ω : Ω) =>
        Real.sqrt t • (saAverage x₀ γ (fun x => matApply A x - b) ξ t ω - xstar))
      atTop id (fun _ => P) (multivariateGaussian 0 (A⁻¹ * S * (A⁻¹).transpose)) := by
  classical
  set γ' : ℕ → ℝ := fun t => if t = 0 then 1 else γ t with hγ'def
  have hγ'eq : ∀ t, 1 ≤ t → γ' t = γ t := fun t ht => by simp [hγ'def, show t ≠ 0 by omega]
  have hpos' : ∀ t, 0 < γ' t := by
    intro t; by_cases h : t = 0
    · simp [hγ'def, h]
    · rw [hγ'eq t (by omega)]; exact hγ.1 t (by omega)
  have hev : γ' =ᶠ[atTop] γ := eventually_atTop.2 ⟨1, hγ'eq⟩
  have hγ'4 : StepCondition4 γ' := by
    refine ⟨fun t _ => hpos' t, hγ.2.1.congr' (EventuallyEq.symm hev), ?_⟩
    have h1 : (fun t => (γ' t - γ' (t + 1)) / γ' t) =ᶠ[atTop] (fun t => (γ t - γ (t + 1)) / γ t) := by
      filter_upwards [eventually_ge_atTop 1] with t ht
      rw [hγ'eq t ht, hγ'eq (t + 1) (by omega)]
    exact (hγ.2.2.congr' h1.symm (EventuallyEq.refl _ _)).trans_eventuallyEq hev.symm
  obtain ⟨-, K, hKα, hKw, hKavg⟩ := lemma2_representation A γ' hA hpos' hγ'4 (x₀ - xstar) (fun _ => 0)
  have hξm : ∀ t, Measurable (ξ t) := fun t => (hξ.adapted t).mono (ℱ.le t) le_rfl
  set X : ℕ → Ω → EuclideanSpace ℝ (Fin N) := fun t ω =>
    (Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply (-A⁻¹) (ξ j ω) with hXdef
  set T3 : ℕ → Ω → EuclideanSpace ℝ (Fin N) := fun t ω =>
    (Real.sqrt t)⁻¹ • ∑ j ∈ Finset.Ico 1 t, matApply (lemW A γ' j t) (ξ j ω) with hT3def
  set X' : ℕ → Ω → EuclideanSpace ℝ (Fin N) := fun t ω => X t ω - T3 t ω with hX'def
  have hcov : (-A⁻¹) * S * (-A⁻¹).transpose = A⁻¹ * S * (A⁻¹).transpose := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hX : TendstoInDistribution X atTop id (fun _ => P)
      (multivariateGaussian 0 (A⁻¹ * S * (A⁻¹).transpose)) := by
    have := noise_sum_clt P ℱ ξ S hξ (-A⁻¹)
    rw [hcov] at this
    exact this
  have hT3 : TendstoInMeasure P T3 atTop (fun _ => 0) :=
    weighted_noise_negligible P ℱ ξ hξ.adapted hξ.memLp hξ.mds hξ.condVar_bdd (lemW A γ') K
      hKw hKavg
  have hXm : ∀ t, Measurable (X t) := fun t =>
    sum_matApply_measurable ξ hξm (fun _ => -A⁻¹) _ _
  have hT3m : ∀ t, Measurable (T3 t) := fun t =>
    sum_matApply_measurable ξ hξm (fun j => lemW A γ' j t) _ _
  have hX' : TendstoInDistribution X' atTop id (fun _ => P)
      (multivariateGaussian 0 (A⁻¹ * S * (A⁻¹).transpose)) := by
    refine tendstoInDistribution_of_tendstoInMeasure_sub X' id hX ?_
      (fun t => ((hXm t).sub (hT3m t)).aemeasurable)
    rw [tendstoInMeasure_iff_norm] at hT3 ⊢
    intro ε hε
    refine (hT3 ε hε).congr (fun t => ?_)
    congr 1; ext ω
    simp only [Set.mem_setOf_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, hX'def]
    rw [show X t ω - T3 t ω - X t ω = -T3 t ω by abel, norm_neg]
  have hYm : ∀ t : ℕ, Measurable (fun ω => Real.sqrt (t : ℝ) •
      (saAverage x₀ γ (fun x => matApply A x - b) ξ t ω - xstar)) := by
    intro t
    have hc : Continuous (fun x => matApply A x - b) := by
      unfold matApply
      exact (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.sub continuous_const
    exact ((saAverage_measurable x₀ γ _ hc ξ hξm t).sub (measurable_const (a := xstar))).const_smul
      (Real.sqrt (t : ℝ))
  refine tendstoInDistribution_of_tendstoInMeasure_sub
    (fun (t : ℕ) ω => Real.sqrt (t : ℝ) • (saAverage x₀ γ (fun x => matApply A x - b) ξ t ω - xstar))
    id hX' ?_ (fun t => (hYm t).aemeasurable)
  refine tendstoInMeasure_of_tendsto_ae (fun t => ((hYm t).sub ((hXm t).sub (hT3m t))).aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  have hT1 : Tendsto (fun t : ℕ => (Real.sqrt t * γ' 0)⁻¹ • matApply (lemAlpha A γ' 0 t) (x₀ - xstar))
      atTop (𝓝 0) := by
    have hγ0 : γ' 0 = 1 := by simp [hγ'def]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : ∀ t : ℕ, ‖(Real.sqrt t * γ' 0)⁻¹ • matApply (lemAlpha A γ' 0 t) (x₀ - xstar)‖
        ≤ (Real.sqrt t)⁻¹ * (|K| * ‖x₀ - xstar‖) := by
      intro t
      rw [norm_smul, hγ0, mul_one, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      exact (matApply_norm_le _ _).trans (mul_le_mul_of_nonneg_right ((hKα t).trans (le_abs_self K))
        (norm_nonneg _))
    have hs : Tendsto (fun t : ℕ => (Real.sqrt t)⁻¹ * (|K| * ‖x₀ - xstar‖)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℕ => Real.sqrt (t : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa using h1.inv_tendsto_atTop.mul_const (|K| * ‖x₀ - xstar‖)
    exact squeeze_zero (fun t => norm_nonneg _) hb hs
  refine hT1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hY : Real.sqrt (t : ℝ) • (saAverage x₀ γ (fun x => matApply A x - b) ξ t ω - xstar)
      = Real.sqrt t • detAverage (x₀ - xstar) γ' (matApply A) (fun s => ξ s ω) t := by
    congr 1
    show (t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, detIterate x₀ γ (fun x => matApply A x - b) (fun s => ξ s ω) i
        - xstar = (t : ℝ)⁻¹ • ∑ i ∈ Finset.range t, detIterate (x₀ - xstar) γ' (matApply A) (fun s => ξ s ω) i
    have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have h1 : ∀ i, detIterate (x₀ - xstar) γ' (matApply A) (fun s => ξ s ω) i
        = detIterate x₀ γ (fun x => matApply A x - b) (fun s => ξ s ω) i - xstar := fun i => by
      rw [detIterate_gamma_congr _ γ γ' hγ'eq, detIterate_linear_shift A b x₀ xstar γ hxstar]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hneg : ∀ j, matApply (-A⁻¹) (ξ j ω) = -matApply A⁻¹ (ξ j ω) := fun j => by
    unfold matApply; simp
  simp only [Pi.sub_apply, hX'def, hXdef, hT3def]
  rw [hY, (lemma2_representation A γ' hA hpos' hγ'4 (x₀ - xstar) (fun s => ξ s ω)).1 t ht]
  simp only [hneg, Finset.sum_neg_distrib, smul_neg]
  abel
