-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_convergence_gamma_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T02:51:25.548246+00:00
-- url     : https://prove2.me/submissions/71f9aad3-06bd-4ce1-acbe-7e1ca751de55

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
import Theorems.hex_3f.hex_5a.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_shift
import Theorems.hex_45.hex_d6.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Polynomial

namespace Gamma0Aux

/-- Integrability on `Icc 0 1` of a continuous, pointwise-bounded function
against a finite measure (CONV-WEAK / CONV-INT1 pattern). -/
theorem intOn_of_continuous_bounded {ν : Measure ℝ} [IsFiniteMeasure ν]
    {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖h u‖ ≤ C) :
    IntegrableOn h (Set.Icc 0 1) ν := by
  haveI : IsFiniteMeasure (ν.restrict (Set.Icc 0 1)) :=
    isFiniteMeasure_of_le ν Measure.restrict_le_self
  apply MeasureTheory.Integrable.mono' (integrable_const C)
  · exact hcont.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
    exact hC u hu

/-- The integral of a polynomial against a finite measure is the
coefficient-weighted sum of the moment integrals (CONV-WEAK pattern). -/
theorem poly_integral (p : ℝ[X]) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
      = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j *
        ∫ u in Set.Icc (0 : ℝ) 1, u ^ j ∂ν := by
  have hexp : (fun u : ℝ => p.eval u)
      = (fun u : ℝ => ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * u ^ j) :=
    funext fun u => Polynomial.eval_eq_sum_range u
  rw [hexp, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul]
  · intro j _
    apply intOn_of_continuous_bounded
      (ν := ν) (C := |p.coeff j|)
    · exact (continuous_const.mul (continuous_pow j)).continuousOn
    · exact abs_nonneg _
    · intro u hu
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
      have h1 : ‖p.coeff j * u ^ j‖ = |p.coeff j| * u ^ j := by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hu0 j)]
      rw [h1]
      calc |p.coeff j| * u ^ j ≤ |p.coeff j| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hu0 hu1) (abs_nonneg _)
        _ = |p.coeff j| := mul_one _

/-- Two finite measures with the same moments on `[0,1]` integrate every
function continuous on `[0,1]` equally (Weierstrass approximation). -/
theorem integral_eq_of_moments_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmom : ∀ k : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂μ
      = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂ν)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ = ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν := by
  obtain ⟨Cg, hCg⟩ : ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g u‖ ≤ C :=
    IsCompact.exists_bound_of_continuousOn isCompact_Icc hg
  have hpoly : ∀ p : ℝ[X], ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂μ
      = ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν := by
    intro p
    rw [poly_integral p μ, poly_integral p ν]
    exact Finset.sum_congr rfl (fun j _ => by rw [hmom j])
  have herr : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ] (p : ℝ[X]) (δ : ℝ), 0 ≤ δ →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g u - p.eval u‖ ≤ δ) →
      ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂ρ
        - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ρ‖ ≤ δ * ρ.real Set.univ := by
    intro ρ hρ p δ hδ0 hpδ
    haveI := hρ
    obtain ⟨Cp, hCp⟩ : ∃ C : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖p.eval u‖ ≤ C :=
      IsCompact.exists_bound_of_continuousOn isCompact_Icc p.continuous.continuousOn
    have hsub : ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ρ
          - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ρ
        = ∫ u in Set.Icc (0 : ℝ) 1, (g u - p.eval u) ∂ρ := by
      rw [← integral_sub]
      · exact intOn_of_continuous_bounded hg (max Cg 0) (le_max_right _ _)
          (fun u hu => le_trans (hCg u hu) (le_max_left _ _))
      · exact intOn_of_continuous_bounded p.continuous.continuousOn (max Cp 0)
          (le_max_right _ _) (fun u hu => le_trans (hCp u hu) (le_max_left _ _))
    rw [hsub]
    haveI : IsFiniteMeasure (ρ.restrict (Set.Icc 0 1)) :=
      isFiniteMeasure_of_le ρ Measure.restrict_le_self
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le_const
      (μ := ρ.restrict (Set.Icc 0 1)) (f := fun u => g u - p.eval u) (C := δ) (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      exact hpδ u hu)
    refine hnorm.trans ?_
    have hreal : (ρ.restrict (Set.Icc 0 1)).real Set.univ ≤ ρ.real Set.univ := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
        Measure.restrict_apply_univ]
      exact (ENNReal.toReal_le_toReal
        (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
          hρ.measure_univ_lt_top))
        (ne_of_lt hρ.measure_univ_lt_top)).2 (measure_mono (Set.subset_univ _))
    exact mul_le_mul_of_nonneg_left hreal hδ0
  set M : ℝ := μ.real Set.univ + ν.real Set.univ with hM
  have hMnn : 0 ≤ M := by
    rw [hM]; exact add_nonneg MeasureTheory.measureReal_nonneg
      MeasureTheory.measureReal_nonneg
  have hclose : ∀ ε : ℝ, 0 < ε →
      ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
        - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν‖ ≤ ε := by
    intro ε hε
    have hδ0 : (0 : ℝ) < ε / (2 * (M + 1)) := by
      apply div_pos hε
      linarith
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg
      (ε / (2 * (M + 1))) hδ0
    set δ : ℝ := ε / (2 * (M + 1)) with hδdef
    have hpδ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖g u - p.eval u‖ ≤ δ :=
      fun u hu => le_of_lt (by rw [norm_sub_rev]; exact hp u hu)
    have hμM : μ.real Set.univ ≤ M := by
      rw [hM]
      exact le_add_of_nonneg_right MeasureTheory.measureReal_nonneg
    have hνM : ν.real Set.univ ≤ M := by
      rw [hM]
      exact le_add_of_nonneg_left MeasureTheory.measureReal_nonneg
    have h1 := (herr μ p δ hδ0.le hpδ).trans
      (mul_le_mul_of_nonneg_left hμM hδ0.le)
    have h2 := (herr ν p δ hδ0.le hpδ).trans
      (mul_le_mul_of_nonneg_left hνM hδ0.le)
    calc ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
          - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν‖
        = ‖(∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
            - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂μ)
          + (∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
            - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν)‖ := by
          rw [hpoly p]; congr 1; ring
      _ ≤ ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
            - ∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂μ‖
          + ‖∫ u in Set.Icc (0 : ℝ) 1, p.eval u ∂ν
            - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν‖ := norm_add_le _ _
      _ ≤ δ * M + δ * M := by
          apply add_le_add h1
          rwa [norm_sub_rev] at h2
      _ = δ * M + δ * M := rfl
      _ ≤ ε / 2 + ε / 2 := by
          have hδM : δ * M ≤ ε / 2 := by
            rw [hδdef, div_mul_eq_mul_div, div_le_iff₀
              (by linarith : (0 : ℝ) < 2 * (M + 1))]
            calc ε * M ≤ ε * (M + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) hε.le
              _ = ε / 2 * (2 * (M + 1)) := by ring
          exact add_le_add hδM hδM
      _ = ε := by ring
  have habs : ‖∫ u in Set.Icc (0 : ℝ) 1, g u ∂μ
      - ∫ u in Set.Icc (0 : ℝ) 1, g u ∂ν‖ ≤ 0 :=
    le_of_forall_pos_le_add (fun ε hε => by
      have h := hclose ε hε; linarith)
  rw [norm_le_zero_iff, sub_eq_zero] at habs
  exact habs

/-- The atom at `0` of a finite measure is determined by its moments on
`[0, 1]`: test against `fun j u => max 0 (1 - j * u) ↓ 1_{{0}}` and use
dominated convergence. -/
theorem atom_zero_eq_of_moments_eq {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmom : ∀ k : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂μ
      = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂ν) :
    μ {0} = ν {0} := by
  have hint : ∀ j : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂μ
      = ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂ν :=
    fun j => integral_eq_of_moments_eq hmom
      (continuous_const.max (continuous_const.sub
        (continuous_const.mul continuous_id))).continuousOn
  have hlim : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ],
      Tendsto (fun j : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂ρ)
        atTop (𝓝 (ρ.real {0})) := by
    intro ρ hρ
    haveI := hρ
    haveI : IsFiniteMeasure (ρ.restrict (Set.Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_of_le ρ Measure.restrict_le_self
    have hInt : ∫ u, Set.indicator {0} (fun _ => (1 : ℝ)) u
          ∂(ρ.restrict (Set.Icc (0 : ℝ) 1)) = ρ.real {0} := by
      rw [MeasureTheory.integral_indicator_const (1 : ℝ) (measurableSet_singleton 0)]
      have hset : (ρ.restrict (Set.Icc (0 : ℝ) 1)) {0} = ρ {0} := by
        rw [Measure.restrict_apply (measurableSet_singleton 0),
          Set.inter_eq_left.2 (Set.singleton_subset_iff.2
            (Set.mem_Icc.2 ⟨le_refl 0, zero_le_one⟩))]
      rw [MeasureTheory.measureReal_def, hset, MeasureTheory.measureReal_def,
        smul_eq_mul, mul_one]
    rw [← hInt]
    apply MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro j
      exact (continuous_const.max (continuous_const.sub
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · exact integrable_const 1
    · intro j
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
      refine max_le (by norm_num) ?_
      have hju : (0 : ℝ) ≤ (j : ℝ) * u := mul_nonneg (Nat.cast_nonneg j) hu0
      linarith
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
      obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
      by_cases hu0' : u = 0
      · subst hu0'
        rw [Set.indicator_of_mem (Set.mem_singleton 0)]
        have hconst : (fun j : ℕ => max (0 : ℝ) (1 - (j : ℝ) * 0)) = fun _ => (1 : ℝ) := by
          funext j; simp
        rw [hconst]
        exact tendsto_const_nhds
      · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu0')
        rw [Set.indicator_of_notMem (by simpa using hu0')]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / u)
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        show ∀ᶠ j : ℕ in atTop, (0 : ℝ) = max 0 (1 - (j : ℝ) * u)
        rw [Filter.eventually_atTop]
        refine ⟨N, fun j hj => ?_⟩
        have hjR : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have hju : (1 : ℝ) < (j : ℝ) * u := by
          calc (1 : ℝ) = (1 / u) * u := (div_mul_cancel₀ 1 (ne_of_gt hupos)).symm
            _ < (j : ℝ) * u :=
                mul_lt_mul_of_pos_right (lt_of_lt_of_le hN hjR) hupos
        exact (max_eq_left (by linarith : (1 : ℝ) - (j : ℝ) * u ≤ 0)).symm
  have hlimμ := hlim μ
  have hlimν := hlim ν
  rw [show (fun j : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂μ)
      = (fun j : ℕ => ∫ u in Set.Icc (0 : ℝ) 1, (max 0 (1 - (j : ℝ) * u)) ∂ν)
      from funext hint] at hlimμ
  have hrealeq : μ.real {0} = ν.real {0} := tendsto_nhds_unique hlimμ hlimν
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def] at hrealeq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).1 hrealeq

/-- `deriv` of a `ContDiffOn` function on `Ioi 0` is again `ContDiffOn`
(KEY-SHIFT's lemma, reproved). -/
theorem contDiffOn_deriv_Ioi' {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv g) (Set.Ioi 0) := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderivWithin ℝ g (Set.Ioi 0)) (Set.Ioi 0) :=
    hg.fderivWithin (uniqueDiffOn_Ioi 0) (by simp)
  have happ : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => fderivWithin ℝ g (Set.Ioi 0) x 1)
      (Set.Ioi 0) :=
    hfd.clm_apply contDiffOn_const
  refine happ.congr (fun x hx => ?_)
  rw [← derivWithin_of_isOpen isOpen_Ioi hx]
  rfl

/-- Every iterated derivative of a `ContDiffOn` function on `Ioi 0` is
again `ContDiffOn` there. -/
theorem contDiffOn_iteratedDeriv' {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi 0)) :
    ∀ n : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDeriv n g) (Set.Ioi 0) := by
  intro n
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact contDiffOn_deriv_Ioi' ih

/-- For a completely monotone `f`, `-deriv f` is antitone on `Ioi 0`
(the integral of `iteratedDeriv 2 f ≥ 0`). -/
theorem neg_deriv_antitone {f : ℝ → ℝ}
    (hf : StochasticOrders.LaplaceTransform.CompletelyMonotone f) :
    AntitoneOn (fun x => -deriv f x) (Set.Ioi 0) := by
  have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) (Set.Ioi 0) := by
    have h := contDiffOn_iteratedDeriv' hf.1 1
    rwa [iteratedDeriv_one] at h
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  show -deriv f y ≤ -deriv f x
  rcases eq_or_lt_of_le hxy with h | h
  · subst h; exact le_refl _
  · have hsub : Set.uIcc x y ⊆ Set.Ioi 0 := by
      intro t ht
      rw [Set.mem_uIcc] at ht
      rcases ht with ht | ht <;> exact Set.mem_Ioi.2 (by linarith [ht.1, hx0])
    have hderiv2 : ∀ t : ℝ, deriv (deriv f) t = iteratedDeriv 2 f t := by
      intro t
      have h2 : iteratedDeriv 2 f = deriv (iteratedDeriv 1 f) := iteratedDeriv_succ
      rw [h2, iteratedDeriv_one]
    have hFTC : deriv f y - deriv f x = ∫ t in x..y, iteratedDeriv 2 f t := by
      have e1 : ∫ t in x..y, deriv (deriv f) t = deriv f y - deriv f x :=
        intervalIntegral.integral_deriv_eq_sub
          (fun t ht => (hcd1.differentiableOn (by simp)).differentiableAt
            (isOpen_Ioi.mem_nhds (hsub ht)))
          (by
            have e : deriv (deriv f) = iteratedDeriv 2 f := funext hderiv2
            rw [e]
            exact ((contDiffOn_iteratedDeriv' hf.1 2).continuousOn.mono hsub).intervalIntegrable)
      rw [← e1]
      apply intervalIntegral.integral_congr
      intro t _
      exact hderiv2 t
    have hnn : 0 ≤ ∫ t in x..y, iteratedDeriv 2 f t := by
      apply intervalIntegral.integral_nonneg h.le
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1, hx0]
      have h2 := hf.2 2 t ht0
      have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
      rwa [hsq, one_mul] at h2
    linarith [hFTC, hnn]

end Gamma0Aux

theorem solution :
  ∀ (f : ℝ → ℝ), StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ (γ : Measure ℝ),
      γ (Set.Icc 0 1)ᶜ = 0 →
      IsFiniteMeasure γ →
      (∀ k : ℕ, f ((k : ℝ) + 1) = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ) →
      γ {0} = 0 := by
  intro f hf γ hγ0 hγfin hmom
  haveI := hγfin
  have hf1 : 0 ≤ f 1 := by
    have h := hf.2 0 1 one_pos
    simpa [iteratedDeriv_zero] using h
  have hmassγ : (γ (Set.Icc (0 : ℝ) 1)).toReal = f 1 := by
    have h0 := hmom 0
    simp only [Nat.cast_zero, zero_add, pow_zero] at h0
    rw [h0, MeasureTheory.setIntegral_const]
    simp [MeasureTheory.measureReal_def]
  rcases eq_or_lt_of_le hf1 with hf1z | hf1pos
  · -- Degenerate case `f 1 = 0`: then `γ (Icc 0 1) = 0`, hence `γ {0} = 0`.
    have hIcc0 : γ (Set.Icc (0 : ℝ) 1) = 0 := by
      have h : (γ (Set.Icc (0 : ℝ) 1)).toReal = 0 := by
        rw [hmassγ, ← hf1z]
      rw [ENNReal.toReal_eq_zero_iff] at h
      rcases h with h | h
      · exact h
      · exact absurd h (measure_ne_top γ _)
    have hle : γ {0} ≤ γ (Set.Icc (0 : ℝ) 1) :=
      measure_mono (Set.singleton_subset_iff.2 ⟨le_refl 0, zero_le_one⟩)
    rw [hIcc0] at hle
    exact le_antisymm hle bot_le
  · -- Main case `0 < f 1`.
    have hcd1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) (Set.Ioi 0) := by
      have h := Gamma0Aux.contDiffOn_iteratedDeriv' hf.1 1
      rwa [iteratedDeriv_one] at h
    have hdiffAt : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ f x :=
      fun x hx => (hf.1.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)
    have hG1nn : 0 ≤ -deriv f 1 := by
      have h := hf.2 1 1 one_pos
      simpa [iteratedDeriv_one] using h
    have hFTC : ∀ h : ℝ, 0 < h →
        f (1 + h) - f 1 = ∫ t in (1 : ℝ)..(1 + h), deriv f t := by
      intro h hh
      have huIcc : Set.uIcc (1 : ℝ) (1 + h) ⊆ Set.Ioi 0 := by
        intro t ht
        rw [Set.mem_uIcc] at ht
        rcases ht with ht | ht <;> exact Set.mem_Ioi.2 (by linarith [ht.1])
      refine (intervalIntegral.integral_deriv_eq_sub ?_ ?_).symm
      · intro t ht
        exact hdiffAt t (Set.mem_Ioi.1 (huIcc ht))
      · exact (hcd1.continuousOn.mono huIcc).intervalIntegrable
    have hbound : ∀ h : ℝ, 0 < h → f 1 - f (1 + h) ≤ h * (-deriv f 1) := by
      intro h hh
      have huIcc : Set.uIcc (1 : ℝ) (1 + h) ⊆ Set.Ioi 0 := by
        intro t ht
        rw [Set.mem_uIcc] at ht
        rcases ht with ht | ht <;> exact Set.mem_Ioi.2 (by linarith [ht.1])
      have hInt : ∫ t in (1 : ℝ)..(1 + h), (-deriv f t) = f 1 - f (1 + h) := by
        rw [intervalIntegral.integral_neg, ← hFTC h hh]
        ring
      rw [← hInt]
      calc ∫ t in (1 : ℝ)..(1 + h), (-deriv f t)
          ≤ ∫ t in (1 : ℝ)..(1 + h), (-deriv f 1) := by
            apply intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) ≤ 1 + h)
            · exact (hcd1.continuousOn.mono huIcc).neg.intervalIntegrable
            · exact intervalIntegrable_const
            · intro t ht
              exact Gamma0Aux.neg_deriv_antitone hf (Set.mem_Ioi.2 one_pos)
                (Set.mem_Ioi.2 (by linarith [ht.1])) ht.1
        _ = h * (-deriv f 1) := by
            rw [intervalIntegral.integral_const]
            simp [smul_eq_mul]
    -- The scale-`N` estimate: `(γ {0}).toReal ≤ 2 * (-deriv f 1) / N`.
    have key : ∀ N : ℕ, 1 ≤ N → (γ {0}).toReal ≤ 2 * (-deriv f 1) / (N : ℝ) := by
      intro N hN
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
      set aN : ℕ → ℝ := fun k => f (1 + (k : ℝ) / (N : ℝ)) with haNdef
      have hausN : ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i
          * (j.choose i : ℝ) * aN (k + i) := by
        intro j k
        have h := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_shift
          f hf ((1 : ℝ) / (N : ℝ)) (one_div_pos.2 hNposR) j k
        refine h.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
        simp only [haNdef]
        have harg : (1 : ℝ) + ((k : ℝ) + (i : ℝ)) * (1 / (N : ℝ))
            = 1 + ((k + i : ℕ) : ℝ) / (N : ℝ) := by
          push_cast
          ring
        rw [harg]
      obtain ⟨γN, hγNsupp, hγNmom⟩ :=
        Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem
          aN hausN
      have hγNmass : (γN (Set.Icc (0 : ℝ) 1)).toReal = f 1 := by
        have h0 := hγNmom 0
        simp only [haNdef] at h0
        simp only [Nat.cast_zero, zero_div, add_zero, pow_zero] at h0
        rw [h0, MeasureTheory.setIntegral_const]
        simp [MeasureTheory.measureReal_def]
      have hγNfin : IsFiniteMeasure γN := by
        refine ⟨?_⟩
        have h1 : γN Set.univ ≤ γN (Set.Icc (0 : ℝ) 1) := by
          have hunion : γN Set.univ
              ≤ γN (Set.Icc (0 : ℝ) 1) + γN (Set.Icc (0 : ℝ) 1)ᶜ := by
            conv_lhs => rw [← Set.union_compl_self (Set.Icc (0 : ℝ) 1)]
            exact measure_union_le _ _
          rwa [hγNsupp, add_zero] at hunion
        refine lt_of_le_of_lt h1 ?_
        by_contra htop
        push_neg at htop
        have htop' : γN (Set.Icc (0 : ℝ) 1) = ⊤ := top_le_iff.1 htop
        rw [htop'] at hγNmass
        simp at hγNmass
        linarith
      haveI := hγNfin
      have hγNrestr : γN.restrict (Set.Icc (0 : ℝ) 1) = γN :=
        Measure.restrict_eq_self_of_ae_mem (MeasureTheory.mem_ae_iff.2 hγNsupp)
      -- The pushforward of `γN` under `u ↦ u ^ N`.
      set φ : ℝ → ℝ := fun u => u ^ N with hφdef
      set ν : Measure ℝ := Measure.map φ γN with hνdef
      have hφmeas : Measurable φ := (continuous_pow N).measurable
      have hνfin : IsFiniteMeasure ν := by
        refine ⟨?_⟩
        rw [hνdef, Measure.map_apply hφmeas MeasurableSet.univ, Set.preimage_univ]
        exact hγNfin.measure_univ_lt_top
      haveI := hνfin
      have hνsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
        rw [hνdef, Measure.map_apply hφmeas (measurableSet_Icc.compl)]
        apply le_antisymm _ bot_le
        refine le_trans (measure_mono ?_) (le_of_eq hγNsupp)
        intro u hu
        by_contra hcon
        simp only [Set.mem_compl_iff, not_not] at hcon
        obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hcon
        exact hu (Set.mem_Icc.2 ⟨pow_nonneg hu0 N, pow_le_one₀ hu0 hu1⟩)
      have hνrestr : ν.restrict (Set.Icc (0 : ℝ) 1) = ν :=
        Measure.restrict_eq_self_of_ae_mem (MeasureTheory.mem_ae_iff.2 hνsupp)
      have hmomν : ∀ k : ℕ, ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂ν
          = ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂γ := by
        intro k
        have h1 : ∫ u in Set.Icc (0 : ℝ) 1, u ^ k ∂ν = ∫ u, u ^ k ∂ν := by
          rw [hνrestr]
        rw [h1, hνdef, MeasureTheory.integral_map hφmeas.aemeasurable
          (continuous_pow k).aestronglyMeasurable]
        simp only [hφdef, ← pow_mul]
        have h2 : ∫ u, u ^ (N * k) ∂γN
            = ∫ u in Set.Icc (0 : ℝ) 1, u ^ (N * k) ∂γN := by
          rw [hγNrestr]
        rw [h2, ← hγNmom (N * k), ← hmom k]
        have harg : aN (N * k) = f ((k : ℝ) + 1) := by
          simp only [haNdef]
          congr 1
          have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNposR
          push_cast
          field_simp
          ring
        exact harg
      have hatom : γ {0} = ν {0} :=
        Gamma0Aux.atom_zero_eq_of_moments_eq (fun k => (hmomν k).symm)
      have hνatom : ν {0} = γN {0} := by
        rw [hνdef, Measure.map_apply hφmeas (measurableSet_singleton 0)]
        congr 1
        ext u
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hφdef]
        show u ^ N = 0 ↔ u = 0
        exact pow_eq_zero_iff (by omega : N ≠ 0)
      -- The atom bound for `γN` via the test function `(1 - u) / (1 - 1/2)`.
      have hI1 : ∫ u in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂γN = f 1 := by
        rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def,
          smul_eq_mul, mul_one]
        exact hγNmass
      have hIu : ∫ u in Set.Icc (0 : ℝ) 1, u ^ 1 ∂γN
          = f (1 + 1 / (N : ℝ)) := by
        have h1 := hγNmom 1
        simp only [haNdef, Nat.cast_one] at h1
        exact h1.symm
      have hC : ∫ u in Set.Icc (0 : ℝ) 1, ((1 - u) / (1 - 1 / 2)) ∂γN
          = 2 * (f 1 - f (1 + 1 / (N : ℝ))) := by
        have heq : (fun u : ℝ => (1 - u) / (1 - 1 / 2))
            = (fun u => (2 : ℝ) * (1 - u)) := by
          funext u; ring
        have hsub : ∫ u in Set.Icc (0 : ℝ) 1, ((1 : ℝ) - u) ∂γN
            = (∫ u in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂γN)
              - ∫ u in Set.Icc (0 : ℝ) 1, u ^ 1 ∂γN := by
          have hfun : (fun u : ℝ => (1 : ℝ) - u) = (fun u => (1 : ℝ) - u ^ 1) :=
            funext fun u => by rw [pow_one]
          rw [hfun, ← integral_sub]
          · exact integrableOn_const
          · have hcont : ContinuousOn (fun u : ℝ => u ^ 1) (Set.Icc (0 : ℝ) 1) :=
              (continuous_pow 1).continuousOn
            refine Gamma0Aux.intOn_of_continuous_bounded hcont (C := 1) (by norm_num) ?_
            intro u hu
            rw [pow_one, Real.norm_eq_abs, abs_of_nonneg hu.1]
            exact hu.2
        rw [heq, integral_const_mul, hsub, hI1, hIu]
      have hboundN : (γN {0}).toReal ≤ 2 * (f 1 - f (1 + 1 / (N : ℝ))) := by
        have hstep1 : (γN {0}).toReal ≤ (γN (Set.Icc (0 : ℝ) (1 / 2))).toReal :=
          (ENNReal.toReal_le_toReal (measure_ne_top γN _) (measure_ne_top γN _)).2
            (measure_mono (Set.singleton_subset_iff.2 ⟨le_refl 0, by norm_num⟩))
        have hA : ∫ u in Set.Icc (0 : ℝ) 1,
              (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) u ∂γN
            = (γN (Set.Icc (0 : ℝ) (1 / 2))).toReal := by
          show ∫ u, (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) u
            ∂(γN.restrict (Set.Icc (0 : ℝ) 1)) = _
          rw [hγNrestr, MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_Icc]
          simp [MeasureTheory.measureReal_def]
        calc (γN {0}).toReal ≤ (γN (Set.Icc (0 : ℝ) (1 / 2))).toReal := hstep1
          _ = ∫ u in Set.Icc (0 : ℝ) 1,
                (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) u ∂γN := hA.symm
          _ ≤ ∫ u in Set.Icc (0 : ℝ) 1, ((1 - u) / (1 - 1 / 2)) ∂γN := by
              have hInd : IntegrableOn ((Set.Icc (0 : ℝ) (1 / 2)).indicator
                    (fun _ => (1 : ℝ))) (Set.Icc (0 : ℝ) 1) γN := by
                haveI : IsFiniteMeasure (γN.restrict (Set.Icc (0 : ℝ) 1)) :=
                  isFiniteMeasure_of_le γN Measure.restrict_le_self
                exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
              have hFun : IntegrableOn (fun u => (1 - u) / (1 - 1 / 2))
                  (Set.Icc (0 : ℝ) 1) γN := by
                refine Gamma0Aux.intOn_of_continuous_bounded (C := 2) ?_ (by norm_num) ?_
                · exact ((continuous_const.sub continuous_id).div_const _).continuousOn
                · intro u hu
                  obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
                  rw [Real.norm_eq_abs,
                    abs_of_nonneg (div_nonneg (by linarith) (by norm_num))]
                  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
                  linarith
              have hPt : ∀ u ∈ Set.Icc (0 : ℝ) 1,
                  (Set.Icc (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) u
                    ≤ (1 - u) / (1 - 1 / 2) := by
                intro u hu
                obtain ⟨hu0, hu1⟩ := Set.mem_Icc.1 hu
                by_cases hu2 : u ∈ Set.Icc (0 : ℝ) (1 / 2)
                · rw [Set.indicator_of_mem hu2]
                  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 2)]
                  have hu2' : u ≤ 1 / 2 := hu2.2
                  linarith
                · rw [Set.indicator_of_notMem hu2]
                  exact div_nonneg (by linarith) (by norm_num)
              exact MeasureTheory.setIntegral_mono_on hInd hFun measurableSet_Icc hPt
          _ = 2 * (f 1 - f (1 + 1 / (N : ℝ))) := hC
      -- Assemble the scale-`N` estimate.
      have hγatom : (γ {0}).toReal = (γN {0}).toReal := by
        rw [hatom, hνatom]
      rw [hγatom]
      refine hboundN.trans ?_
      have hfb := hbound (1 / (N : ℝ)) (one_div_pos.2 hNposR)
      calc 2 * (f 1 - f (1 + 1 / (N : ℝ)))
          ≤ 2 * ((1 / (N : ℝ)) * (-deriv f 1)) :=
            mul_le_mul_of_nonneg_left hfb (by norm_num)
        _ = 2 * (-deriv f 1) / (N : ℝ) := by
            ring
    -- Archimedean finish.
    by_cases hγ0' : γ {0} = 0
    · exact hγ0'
    · exfalso
      have hpos : 0 < (γ {0}).toReal := by
        have h1 : (γ {0}).toReal ≠ 0 := by
          intro hz
          rw [ENNReal.toReal_eq_zero_iff] at hz
          rcases hz with hz | hz
          · exact hγ0' hz
          · exact measure_ne_top γ _ hz
        exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h1)
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (-deriv f 1) / (γ {0}).toReal)
      have hN1 : 1 ≤ N := by
        by_contra hc
        push_neg at hc
        interval_cases N
        simp only [Nat.cast_zero] at hN
        have hnn : 0 ≤ 2 * (-deriv f 1) / (γ {0}).toReal :=
          div_nonneg (mul_nonneg (by norm_num) hG1nn) hpos.le
        linarith
      have hkey := key N hN1
      have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
      have hlt : 2 * (-deriv f 1) / (N : ℝ) < (γ {0}).toReal := by
        rw [div_lt_iff₀ hNposR, mul_comm ((γ {0}).toReal) (N : ℝ)]
        exact (div_lt_iff₀ hpos).1 hN
      linarith
