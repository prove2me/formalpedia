-- Prove2me | solution 1 for FractionalTorusHeatTrace.eq_of_laplace_eq_of_supported_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-02T15:10:48.259552+00:00
-- url     : https://prove2.me/submissions/f202aaaf-3ddc-4a78-905a-050db5cba44c

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace FractionalTorusHeatTrace

/-- Auxiliary bounded continuous map `u ↦ exp (-max u 0)` taking values in `[0, 1]`. -/
private noncomputable def expNegMax (u : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-max u 0),
    (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right u 0))⟩

private lemma continuous_expNegMax : Continuous expNegMax :=
  Continuous.subtype_mk
    (Real.continuous_exp.comp (continuous_id.max continuous_const).neg) _

private lemma integral_expNegMax_pow_eq
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ (Set.Iic 0) = 0) (h₂ : μ₂ (Set.Iic 0) = 0)
    (hlap : ∀ lam : ℝ, 0 ≤ lam →
      ∫ u : ℝ, Real.exp (-lam * u) ∂μ₁ = ∫ u : ℝ, Real.exp (-lam * u) ∂μ₂)
    (k : ℕ) :
    ∫ u : ℝ, ((expNegMax u : ℝ)) ^ k ∂μ₁ = ∫ u : ℝ, ((expNegMax u : ℝ)) ^ k ∂μ₂ := by
  have hcongr : ∀ (μ : Measure ℝ), μ (Set.Iic 0) = 0 →
      ∫ u : ℝ, ((expNegMax u : ℝ)) ^ k ∂μ = ∫ u : ℝ, Real.exp (-(k : ℝ) * u) ∂μ := by
    intro μ hμ
    refine integral_congr_ae ?_
    have hpos : ∀ᵐ u ∂μ, 0 < u := by
      rw [ae_iff]
      simpa [Set.Iic, not_lt] using hμ
    filter_upwards [hpos] with u hu
    simp only [expNegMax, max_eq_left hu.le, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hcongr μ₁ h₁, hcongr μ₂ h₂]
  exact hlap (k : ℝ) (Nat.cast_nonneg k)

private lemma integral_poly_comp_expNegMax_eq
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ (Set.Iic 0) = 0) (h₂ : μ₂ (Set.Iic 0) = 0)
    (hlap : ∀ lam : ℝ, 0 ≤ lam →
      ∫ u : ℝ, Real.exp (-lam * u) ∂μ₁ = ∫ u : ℝ, Real.exp (-lam * u) ∂μ₂)
    (p : Polynomial ℝ) :
    ∫ u : ℝ, p.eval (expNegMax u : ℝ) ∂μ₁ = ∫ u : ℝ, p.eval (expNegMax u : ℝ) ∂μ₂ := by
  have hint : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ℕ),
      Integrable (fun u : ℝ => p.coeff i * ((expNegMax u : ℝ)) ^ i) μ := by
    intro μ _ i
    refine Integrable.of_bound
      ((continuous_const.mul ((continuous_subtype_val.comp continuous_expNegMax).pow i)).aestronglyMeasurable)
      |p.coeff i| (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have h0 : 0 ≤ (expNegMax u : ℝ) := (expNegMax u).2.1
    have h1 : (expNegMax u : ℝ) ≤ 1 := (expNegMax u).2.2
    have hpow : |(expNegMax u : ℝ)| ^ i ≤ 1 := by
      rw [abs_of_nonneg h0]
      exact pow_le_one₀ h0 h1
    nlinarith [abs_nonneg (p.coeff i)]
  have hexpand : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      ∫ u : ℝ, p.eval (expNegMax u : ℝ) ∂μ =
        ∑ i ∈ p.support, p.coeff i * ∫ u : ℝ, ((expNegMax u : ℝ)) ^ i ∂μ := by
    intro μ _
    simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [integral_finsetSum _ (fun i _ => hint μ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_const_mul _ _
  rw [hexpand μ₁, hexpand μ₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_expNegMax_pow_eq μ₁ μ₂ h₁ h₂ hlap i]

private lemma integral_continuous_comp_expNegMax_eq
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ (Set.Iic 0) = 0) (h₂ : μ₂ (Set.Iic 0) = 0)
    (hlap : ∀ lam : ℝ, 0 ≤ lam →
      ∫ u : ℝ, Real.exp (-lam * u) ∂μ₁ = ∫ u : ℝ, Real.exp (-lam * u) ∂μ₂)
    (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∫ u : ℝ, f (expNegMax u) ∂μ₁ = ∫ u : ℝ, f (expNegMax u) ∂μ₂ := by
  have hcomp_int : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
      (g : C(Set.Icc (0 : ℝ) 1, ℝ)), Integrable (fun u : ℝ => g (expNegMax u)) μ := by
    intro μ _ g
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    refine Integrable.of_bound
      (g.continuous.comp continuous_expNegMax).aestronglyMeasurable (max C 0)
      (ae_of_all _ fun u => ?_)
    exact (hC (expNegMax u) (Set.mem_univ _)).trans (le_max_left _ _)
  have hdiff_le : ∀ ε : ℝ, 0 < ε →
      |∫ u : ℝ, f (expNegMax u) ∂μ₁ - ∫ u : ℝ, f (expNegMax u) ∂μ₂| ≤ ε := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (0 : ℝ) 1 f (ε / 2) (half_pos hε)
    rw [ContinuousMap.norm_lt_iff _ (half_pos hε)] at hp
    let pC : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x => p.eval (x : ℝ), p.continuous.comp continuous_subtype_val⟩
    have hpeq : ∫ u : ℝ, pC (expNegMax u) ∂μ₁ = ∫ u : ℝ, pC (expNegMax u) ∂μ₂ :=
      integral_poly_comp_expNegMax_eq μ₁ μ₂ h₁ h₂ hlap p
    have hbound : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        |∫ u : ℝ, f (expNegMax u) ∂μ - ∫ u : ℝ, pC (expNegMax u) ∂μ| ≤ ε / 2 := by
      intro μ _
      rw [← integral_sub (hcomp_int μ f) (hcomp_int μ pC)]
      calc
        |∫ u : ℝ, (f (expNegMax u) - pC (expNegMax u)) ∂μ|
            ≤ ∫ u : ℝ, |f (expNegMax u) - pC (expNegMax u)| ∂μ := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun u => f (expNegMax u) - pC (expNegMax u))
        _ ≤ ∫ _ : ℝ, (ε / 2) ∂μ := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const _) (ae_of_all _ fun u => ?_)
              have hdiff := hp (expNegMax u)
              simp only [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at hdiff
              change |p.eval (expNegMax u : ℝ) - f (expNegMax u)| < ε / 2 at hdiff
              dsimp only
              rw [abs_sub_comm]
              exact hdiff.le
        _ = ε / 2 := by simp
    have htri : |∫ u : ℝ, f (expNegMax u) ∂μ₁ - ∫ u : ℝ, f (expNegMax u) ∂μ₂| ≤
        |∫ u : ℝ, f (expNegMax u) ∂μ₁ - ∫ u : ℝ, pC (expNegMax u) ∂μ₁| +
        |∫ u : ℝ, f (expNegMax u) ∂μ₂ - ∫ u : ℝ, pC (expNegMax u) ∂μ₂| := by
      rw [hpeq]
      have := abs_sub_le (∫ u : ℝ, f (expNegMax u) ∂μ₁)
        (∫ u : ℝ, pC (expNegMax u) ∂μ₂) (∫ u : ℝ, f (expNegMax u) ∂μ₂)
      rwa [abs_sub_comm (∫ u : ℝ, pC (expNegMax u) ∂μ₂)] at this
    linarith [hbound μ₁, hbound μ₂]
  have habs0 : |∫ u : ℝ, f (expNegMax u) ∂μ₁ - ∫ u : ℝ, f (expNegMax u) ∂μ₂| = 0 := by
    by_contra hne
    have hpos : 0 < |∫ u : ℝ, f (expNegMax u) ∂μ₁ - ∫ u : ℝ, f (expNegMax u) ∂μ₂| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    linarith [hdiff_le _ (half_pos hpos)]
  exact sub_eq_zero.mp (abs_eq_zero.mp habs0)

theorem eq_of_laplace_eq_of_supported_pos_proof
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ (Set.Iic 0) = 0) (h₂ : μ₂ (Set.Iic 0) = 0)
    (hlap : ∀ lam : ℝ, 0 ≤ lam →
      ∫ u : ℝ, Real.exp (-lam * u) ∂μ₁ = ∫ u : ℝ, Real.exp (-lam * u) ∂μ₂) :
    μ₁ = μ₂ := by
  have hIic : ∀ a : ℝ, μ₁ (Set.Iic a) = μ₂ (Set.Iic a) := by
    intro a
    by_cases ha : a ≤ 0
    · have hsub : Set.Iic a ⊆ Set.Iic 0 := Set.Iic_subset_Iic.mpr ha
      rw [measure_mono_null hsub h₁, measure_mono_null hsub h₂]
    · push Not at ha
      let c : ℝ := Real.exp (-a)
      let ramp : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) := fun k =>
        ⟨fun x => min 1 (max 0 (1 + ((k : ℝ) + 1) * ((x : ℝ) - c))), by
          exact continuous_const.min (continuous_const.max
            (continuous_const.add (continuous_const.mul
              (continuous_subtype_val.sub continuous_const))))⟩
      have htend : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Iic 0) = 0 →
          Tendsto (fun k => ∫ u : ℝ, ramp k (expNegMax u) ∂μ) atTop
            (nhds (μ (Set.Iic a)).toReal) := by
        intro μ _ hμ
        have hlim : ∫ u : ℝ, (Set.Iic a).indicator (fun _ => (1 : ℝ)) u ∂μ =
            (μ (Set.Iic a)).toReal := by
          rw [integral_indicator measurableSet_Iic, integral_const, smul_eq_mul, mul_one,
            Measure.real, Measure.restrict_apply_univ]
        rw [← hlim]
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => ((ramp k).continuous.comp continuous_expNegMax).aestronglyMeasurable)
          (integrable_const 1)
          (fun k => ae_of_all _ fun u => ?_) ?_
        · rw [Real.norm_eq_abs, abs_of_nonneg]
          · exact min_le_left _ _
          · exact le_min zero_le_one (le_max_left _ _)
        · have hpos : ∀ᵐ u ∂μ, 0 < u := by
            rw [ae_iff]; simpa [Set.Iic, not_lt] using hμ
          filter_upwards [hpos] with u hu
          have hφ : (expNegMax u : ℝ) = Real.exp (-u) := by
            simp [expNegMax, max_eq_left hu.le]
          by_cases hua : u ≤ a
          · have hge : c ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg hua)
            have hconst : ∀ k : ℕ, ramp k (expNegMax u) = (Set.Iic a).indicator (fun _ => 1) u := by
              intro k
              rw [Set.indicator_of_mem (Set.mem_Iic.mpr hua)]
              change min 1 (max 0 (1 + ((k : ℝ) + 1) * ((expNegMax u : ℝ) - c))) = 1
              rw [hφ]
              have h1 : 1 ≤ 1 + ((k : ℝ) + 1) * (Real.exp (-u) - c) := by
                nlinarith [Nat.cast_nonneg (α := ℝ) k]
              rw [max_eq_right (by linarith), min_eq_left h1]
            simp [hconst]
          · push Not at hua
            have hlt : Real.exp (-u) < c := Real.exp_lt_exp.mpr (neg_lt_neg hua)
            have hgap : 0 < c - Real.exp (-u) := sub_pos.mpr hlt
            obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c - Real.exp (-u)))
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
            rw [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hua))]
            change min 1 (max 0 (1 + ((k : ℝ) + 1) * ((expNegMax u : ℝ) - c))) = 0
            rw [hφ]
            have hk_ge : 1 / (c - Real.exp (-u)) < (k : ℝ) + 1 := by
              have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              linarith
            have hle0 : 1 + ((k : ℝ) + 1) * (Real.exp (-u) - c) ≤ 0 := by
              have hprod : 1 < ((k : ℝ) + 1) * (c - Real.exp (-u)) :=
                (div_lt_iff₀ hgap).mp hk_ge
              linarith
            rw [max_eq_left hle0, min_eq_right zero_le_one]
      have heq_seq : (fun k => ∫ u : ℝ, ramp k (expNegMax u) ∂μ₁) =
          (fun k => ∫ u : ℝ, ramp k (expNegMax u) ∂μ₂) := by
        funext k
        exact integral_continuous_comp_expNegMax_eq μ₁ μ₂ h₁ h₂ hlap (ramp k)
      have htoReal : (μ₁ (Set.Iic a)).toReal = (μ₂ (Set.Iic a)).toReal :=
        tendsto_nhds_unique (htend μ₁ h₁) (heq_seq ▸ htend μ₂ h₂)
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp htoReal
  refine ext_of_generate_finite (Set.range Set.Iic)
    (borel_eq_generateFrom_Iic ℝ) ?_ ?_ (by simp)
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact ⟨min a b, (Set.Iic_inter_Iic).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact hIic a

end FractionalTorusHeatTrace

theorem solution
    (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : μ₁ (Set.Iic 0) = 0) (h₂ : μ₂ (Set.Iic 0) = 0)
    (hlap : ∀ lam : ℝ, 0 ≤ lam →
      ∫ u : ℝ, Real.exp (-lam * u) ∂μ₁ = ∫ u : ℝ, Real.exp (-lam * u) ∂μ₂) :
    μ₁ = μ₂ := by
  exact FractionalTorusHeatTrace.eq_of_laplace_eq_of_supported_pos_proof μ₁ μ₂ h₁ h₂ hlap
