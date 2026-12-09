-- Prove2me | solution 1 for levy_foundations_public_weighted_prokhorov_compactness
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T07:24:05.5266+00:00
-- url     : https://prove2.me/submissions/291924a2-b5a5-47fc-a110-a7ab11d22539

import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
import Theorems.hex_2f.hex_83.Thm_levy_foundations_public_prob_topup_normalises
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (μ : ℕ → Measure ℝ) (a : ℕ → ℝ)
    (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (ha : ∀ n, 0 < a n)
    (hMass : ∃ C : ℝ, ∀ n,
      a n * ∫ x, min (1 : ℝ) (x ^ 2) ∂(μ n) ≤ C)
    (hTail : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧
      ∀ n, a n * ((μ n) (largeSet R)).toReal ≤ δ) :
    ∃ η : Measure ℝ, IsFiniteMeasure η ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ g : BoundedContinuousFunction ℝ ℝ, g 0 = 0 →
          Tendsto (fun n => a (φ n) *
            ∫ x, min (1 : ℝ) (x ^ 2) * g x ∂(μ (φ n)))
            atTop (𝓝 (∫ x, g x ∂η)) := by
  have hw_nonneg : ∀ x : ℝ, 0 ≤ min (1 : ℝ) (x ^ 2) :=
    fun x => le_min zero_le_one (sq_nonneg x)
  have hw_le_one : ∀ x : ℝ, min (1 : ℝ) (x ^ 2) ≤ 1 :=
    fun x => min_le_left _ _
  have hw_cont : Continuous (fun x : ℝ => min (1 : ℝ) (x ^ 2)) :=
    continuous_const.min (continuous_pow 2)
  have hw_meas : Measurable (fun x : ℝ => min (1 : ℝ) (x ^ 2)) :=
    hw_cont.measurable
  have hw_int : ∀ n, Integrable (fun x : ℝ => min (1 : ℝ) (x ^ 2)) (μ n) := by
    intro n
    haveI := hprob n
    apply Integrable.of_bound hw_cont.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg x)]
    exact hw_le_one x
  have hm_nonneg : ∀ n, 0 ≤ a n * ∫ x, min (1 : ℝ) (x ^ 2) ∂(μ n) := by
    intro n
    apply mul_nonneg (le_of_lt (ha n))
    apply integral_nonneg_of_ae
    filter_upwards with x using hw_nonneg x
  obtain ⟨C, hC⟩ := hMass
  by_cases hCpos : 0 < C
  · -- Main case: positive uniform mass bound.
    -- Weighted finite measures `ν n`, normalised to probabilities `P n`
    -- by the proved Dirac top-up lemma; tightness from `hTail`.
    let ν : ℕ → Measure ℝ := fun n =>
      ENNReal.ofReal (a n) •
        (μ n).withDensity (fun x => ENNReal.ofReal (min (1 : ℝ) (x ^ 2)))
    have hν : ∀ n, ν n = ENNReal.ofReal (a n) •
        (μ n).withDensity (fun x => ENNReal.ofReal (min (1 : ℝ) (x ^ 2))) :=
      fun n => rfl
    have hρ_mass : ∀ n, ((μ n).withDensity
        (fun x => ENNReal.ofReal (min (1 : ℝ) (x ^ 2)))) Set.univ
        = ENNReal.ofReal (∫ x, min (1 : ℝ) (x ^ 2) ∂(μ n)) := by
      intro n
      have hnn : 0 ≤ᵐ[μ n] (fun x : ℝ => min (1 : ℝ) (x ^ 2)) := by
        filter_upwards with x using hw_nonneg x
      rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ]
      simp only [MeasureTheory.setLIntegral_univ]
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hw_int n) hnn).symm
    have hν_mass : ∀ n, (ν n) Set.univ ≤ ENNReal.ofReal C := by
      intro n
      rw [hν n, MeasureTheory.Measure.smul_apply, smul_eq_mul, hρ_mass n,
        ← ENNReal.ofReal_mul (le_of_lt (ha n))]
      exact ENNReal.ofReal_le_ofReal (hC n)
    have hν_univ_lt : ∀ n, (ν n) Set.univ < ⊤ :=
      fun n => lt_of_le_of_lt (hν_mass n) ENNReal.ofReal_lt_top
    let P : ℕ → ProbabilityMeasure ℝ := fun n =>
      ⟨ENNReal.ofReal C⁻¹ • ν n +
        (ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C - (ν n) Set.univ)) •
          Measure.dirac (0 : ℝ),
       levy_foundations_public_prob_topup_normalises _ C hCpos (hν_mass n)⟩
    have hP : ∀ n, ((P n : ProbabilityMeasure ℝ) : Measure ℝ) =
        ENNReal.ofReal C⁻¹ • ν n +
          (ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C - (ν n) Set.univ)) •
            Measure.dirac (0 : ℝ) :=
      fun n => rfl
    -- Tightness of the `P n`, from `hTail` and `min (1, x²) ≤ 1`.
    have hTight : IsTightMeasureSet
        {((μ' : ProbabilityMeasure ℝ) : Measure ℝ) | μ' ∈ Set.range P} := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε hε
      by_cases hεtop : ε = ⊤
      · subst hεtop
        exact ⟨∅, isCompact_empty, fun _ _ => le_top⟩
      · have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
        obtain ⟨R, hR, hRt⟩ := hTail (ε.toReal * C) (mul_pos hεreal hCpos)
        have hlarge_meas : MeasurableSet (largeSet R) := by
          show MeasurableSet {x : ℝ | R ≤ |x|}
          exact measurableSet_le measurable_const continuous_abs.measurable
        have h0_notmem : (0 : ℝ) ∉ largeSet R := by
          show ¬ R ≤ |(0 : ℝ)|
          rw [abs_zero]
          exact not_le_of_gt hR
        have hν_large : ∀ n, (ν n) (largeSet R) ≤ ENNReal.ofReal (ε.toReal * C) := by
          intro n
          haveI := hprob n
          have hle : (∫⁻ x in largeSet R,
                ENNReal.ofReal (min (1 : ℝ) (x ^ 2)) ∂(μ n)) ≤ (μ n) (largeSet R) := by
            calc (∫⁻ x in largeSet R,
                    ENNReal.ofReal (min (1 : ℝ) (x ^ 2)) ∂(μ n))
                ≤ ∫⁻ _ in largeSet R, (1 : ℝ≥0∞) ∂(μ n) := by
                  apply lintegral_mono_ae
                  filter_upwards with x
                  rw [← ENNReal.ofReal_one]
                  exact ENNReal.ofReal_le_ofReal (hw_le_one x)
              _ = (μ n) (largeSet R) := by simp [MeasureTheory.setLIntegral_const]
          have hμle : (μ n) (largeSet R) ≤ ENNReal.ofReal (ε.toReal * C / a n) := by
            have hfin : (μ n) (largeSet R) ≠ ⊤ := measure_ne_top _ _
            have htoReal : ((μ n) (largeSet R)).toReal ≤ ε.toReal * C / a n := by
              rw [le_div_iff₀ (ha n),
                mul_comm (((μ n) (largeSet R)).toReal) (a n)]
              exact hRt n
            calc (μ n) (largeSet R)
                = ENNReal.ofReal (((μ n) (largeSet R)).toReal) :=
                  (ENNReal.ofReal_toReal hfin).symm
              _ ≤ ENNReal.ofReal (ε.toReal * C / a n) :=
                  ENNReal.ofReal_le_ofReal htoReal
          rw [hν n, MeasureTheory.Measure.smul_apply, smul_eq_mul,
            MeasureTheory.withDensity_apply _ hlarge_meas]
          calc ENNReal.ofReal (a n) *
                (∫⁻ x in largeSet R, ENNReal.ofReal (min (1 : ℝ) (x ^ 2)) ∂(μ n))
              ≤ ENNReal.ofReal (a n) * (μ n) (largeSet R) :=
                mul_le_mul_of_nonneg_left hle zero_le
            _ ≤ ENNReal.ofReal (a n) * ENNReal.ofReal (ε.toReal * C / a n) :=
                mul_le_mul_of_nonneg_left hμle zero_le
            _ = ENNReal.ofReal (ε.toReal * C) := by
                rw [← ENNReal.ofReal_mul (le_of_lt (ha n))]
                congr 1
                have han : a n ≠ 0 := ne_of_gt (ha n)
                calc a n * (ε.toReal * C / a n)
                    = ε.toReal * C * (a n / a n) := by ring
                  _ = ε.toReal * C := by rw [div_self han, mul_one]
        refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun μ hμ => ?_⟩
        obtain ⟨μ', ⟨n, rfl⟩, rfl⟩ := hμ
        calc ((P n : ProbabilityMeasure ℝ) : Measure ℝ) (Metric.closedBall 0 R)ᶜ
            ≤ ((P n : ProbabilityMeasure ℝ) : Measure ℝ) (largeSet R) := by
              apply measure_mono
              intro x hx
              rw [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
              exact le_of_lt (lt_of_not_ge hx)
          _ = ENNReal.ofReal C⁻¹ * (ν n) (largeSet R) := by
              have hdirac : Measure.dirac (0 : ℝ) (largeSet R) = 0 := by
                rw [MeasureTheory.Measure.dirac_apply]
                exact Set.indicator_of_notMem h0_notmem _
              simp only [hP n, MeasureTheory.Measure.add_apply,
                MeasureTheory.Measure.smul_apply, smul_eq_mul, hdirac, mul_zero,
                add_zero]
          _ ≤ ENNReal.ofReal C⁻¹ * ENNReal.ofReal (ε.toReal * C) :=
              mul_le_mul_of_nonneg_left (hν_large n) zero_le
          _ = ε := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hCpos))]
              have hCne : C ≠ 0 := ne_of_gt hCpos
              have hmul : C⁻¹ * (ε.toReal * C) = ε.toReal := by
                calc C⁻¹ * (ε.toReal * C) = ε.toReal * (C⁻¹ * C) := by ring
                  _ = ε.toReal := by rw [inv_mul_cancel₀ hCne, mul_one]
              rw [hmul, ENNReal.ofReal_toReal hεtop]
    -- Prokhorov: compact closure, hence a convergent subsequence.
    have hComp : IsCompact (closure (Set.range P)) :=
      isCompact_closure_of_isTightMeasureSet hTight
    obtain ⟨Q, -, φ, hφ, hconv⟩ :=
      hComp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
    have hInt : ∀ g : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n => ∫ x, g x ∂(((P (φ n) : ProbabilityMeasure ℝ)) : Measure ℝ))
          atTop (𝓝 (∫ x, g x ∂((Q : ProbabilityMeasure ℝ) : Measure ℝ))) :=
      fun g => ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv g
    -- The weighted integral against `ν n` is the `μ n`-integral.
    have hν_int : ∀ (g : BoundedContinuousFunction ℝ ℝ) (n : ℕ),
        ∫ x, g x ∂(ν n)
          = a n * ∫ x, min (1 : ℝ) (x ^ 2) * g x ∂(μ n) := by
      intro g n
      rw [hν n, integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt (ha n)),
        smul_eq_mul]
      congr 1
      rw [integral_withDensity_eq_integral_toReal_smul
        (Measurable.ennreal_ofReal hw_meas)
        (by filter_upwards with x; exact ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (hw_nonneg x), smul_eq_mul]
    -- The `P n`-integral is the scaled weighted integral (`g 0 = 0` kills Dirac).
    have hIdent : ∀ (g : BoundedContinuousFunction ℝ ℝ) (hg0 : g 0 = 0) (n : ℕ),
        ∫ x, g x ∂(((P n : ProbabilityMeasure ℝ)) : Measure ℝ)
          = C⁻¹ * (a n * ∫ x, min (1 : ℝ) (x ^ 2) * g x ∂(μ n)) := by
      intro g hg0 n
      haveI hνfin : IsFiniteMeasure (ν n) := ⟨hν_univ_lt n⟩
      have hgiν : Integrable (fun x => g x) (ν n) :=
        BoundedContinuousFunction.integrable _ _
      have hgi1 : Integrable (fun x => g x) (ENNReal.ofReal C⁻¹ • ν n) :=
        hgiν.smul_measure ENNReal.ofReal_ne_top
      have hgi2 : Integrable (fun x => g x)
          ((ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C - (ν n) Set.univ)) •
            Measure.dirac (0 : ℝ)) := by
        apply MeasureTheory.Integrable.smul_measure _ ?_
        · exact BoundedContinuousFunction.integrable _ _
        · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.sub_ne_top ENNReal.ofReal_ne_top)
      calc ∫ x, g x ∂(((P n : ProbabilityMeasure ℝ)) : Measure ℝ)
          = ∫ x, g x ∂(ENNReal.ofReal C⁻¹ • ν n) +
              ∫ x, g x ∂((ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C - (ν n) Set.univ)) •
                Measure.dirac (0 : ℝ)) := by
            rw [hP n]
            exact integral_add_measure hgi1 hgi2
        _ = (ENNReal.ofReal C⁻¹).toReal * ∫ x, g x ∂(ν n) +
              (ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C - (ν n) Set.univ)).toReal * g 0 := by
            have e1 : ∫ x, g x ∂(ENNReal.ofReal C⁻¹ • ν n)
                = (ENNReal.ofReal C⁻¹).toReal * ∫ x, g x ∂(ν n) := by
              rw [integral_smul_measure, smul_eq_mul]
            have e2 : ∫ x, g x ∂((ENNReal.ofReal C⁻¹ *
                  (ENNReal.ofReal C - (ν n) Set.univ)) • Measure.dirac (0 : ℝ))
                = (ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C - (ν n) Set.univ)).toReal * g 0 := by
              rw [integral_smul_measure, integral_dirac, smul_eq_mul]
            rw [e1, e2]
        _ = C⁻¹ * (a n * ∫ x, min (1 : ℝ) (x ^ 2) * g x ∂(μ n)) := by
            rw [hg0, mul_zero, add_zero, hν_int,
              ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hCpos))]
    refine ⟨ENNReal.ofReal C • ((Q : ProbabilityMeasure ℝ) : Measure ℝ), ?_,
      φ, hφ, fun g hg0 => ?_⟩
    · exact ⟨by
        have hQu : ((Q : ProbabilityMeasure ℝ) : Measure ℝ) Set.univ = 1 := measure_univ
        rw [MeasureTheory.Measure.smul_apply, smul_eq_mul, hQu, mul_one]
        exact ENNReal.ofReal_lt_top⟩
    · have hrewrite : (fun n => a (φ n) *
            ∫ x, min (1 : ℝ) (x ^ 2) * g x ∂(μ (φ n)))
          = fun n => C * ∫ x, g x ∂(((P (φ n) : ProbabilityMeasure ℝ)) : Measure ℝ) := by
        funext n
        rw [hIdent g hg0 (φ n), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hCpos),
          one_mul]
      rw [hrewrite]
      have hη_int : ∫ x, g x ∂(ENNReal.ofReal C • ((Q : ProbabilityMeasure ℝ) : Measure ℝ))
          = C * ∫ x, g x ∂((Q : ProbabilityMeasure ℝ) : Measure ℝ) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (le_of_lt hCpos),
          smul_eq_mul]
      rw [hη_int]
      exact (hInt g).const_mul C
  · -- Degenerate case: `C ≤ 0`, so every weighted mass is `0`.
    push_neg at hCpos
    have hm_zero : ∀ n, a n * ∫ x, min (1 : ℝ) (x ^ 2) ∂(μ n) = 0 := by
      intro n
      exact le_antisymm (le_trans (hC n) hCpos) (hm_nonneg n)
    have hint_zero : ∀ n, ∫ x, min (1 : ℝ) (x ^ 2) ∂(μ n) = 0 := by
      intro n
      rcases mul_eq_zero.mp (hm_zero n) with h | h
      · exact absurd h (ne_of_gt (ha n))
      · exact h
    refine ⟨0, ⟨by simp⟩, id, strictMono_id, fun g hg0 => ?_⟩
    have hterm : ∀ n, a n * ∫ x, min (1 : ℝ) (x ^ 2) * g x ∂(μ n) = 0 := by
      intro n
      have hw_ae : (fun x : ℝ => min (1 : ℝ) (x ^ 2)) =ᵐ[μ n] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (by filter_upwards with x using hw_nonneg x) (hw_int n)).mp (hint_zero n)
      have h0 : (fun x : ℝ => min (1 : ℝ) (x ^ 2) * g x) =ᵐ[μ n] 0 := by
        filter_upwards [hw_ae] with x hx
        simp [hx]
      rw [integral_eq_zero_of_ae h0, mul_zero]
    show Tendsto (fun n => a n * ∫ x, min (1 : ℝ) (x ^ 2) * g x ∂(μ n)) atTop
      (𝓝 (∫ x, g x ∂(0 : Measure ℝ)))
    simp only [hterm]
    simp
