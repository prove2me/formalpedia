-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation_changeOfVariables_key_tight
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T22:01:30.09579+00:00
-- url     : https://prove2.me/submissions/2d87248b-65d6-4664-aa19-4c10df48c2be

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem solution :
  ∀ (σ : ℕ → FiniteMeasure ℝ),
    (∀ m : ℕ, (σ m : Measure ℝ) (Set.Iio 0) = 0) →
    (∀ m : ℕ, (σ m : Measure ℝ) Set.univ ≤ 1) →
    (∀ m : ℕ, ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal t ∂(σ m : Measure ℝ) ≤ 1) →
    ∃ τ : FiniteMeasure ℝ, (τ : Measure ℝ) (Set.Iio 0) = 0 ∧
      MapClusterPt τ atTop σ := by
  intro σ hsupp hmass hfm
  have ha0 : ∀ n : ℕ, ((n : ℝ≥0∞) + 1) ≠ 0 := by
    intro n
    have hpos : (0 : ℝ≥0∞) < (n : ℝ≥0∞) + 1 :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left zero_le)
    exact ne_of_gt hpos
  have hcoe : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ = ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro n
    rw [ENNReal.coe_inv (by positivity : ((n : ℝ≥0) + 1) ≠ 0), ENNReal.coe_add,
      ENNReal.coe_natCast, ENNReal.coe_one]
  -- Markov bound at level n+1, from the uniform first-moment bound.
  have hmarkov : ∀ m n : ℕ, (σ m : Measure ℝ) (Set.Icc 0 ((n : ℝ) + 1))ᶜ
      ≤ ((((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro m n
    have hsub : (Set.Icc 0 ((n : ℝ) + 1))ᶜ ⊆ Set.Iio 0 ∪ Set.Ioi ((n : ℝ) + 1) := by
      intro t ht
      by_cases h0 : t < 0
      · exact Or.inl h0
      · refine Or.inr ?_
        show (n : ℝ) + 1 < t
        by_contra hle
        push_neg at hle
        exact ht (Set.mem_Icc.mpr ⟨not_lt.mp h0, hle⟩)
    have h1 : (σ m : Measure ℝ) (Set.Icc 0 ((n : ℝ) + 1))ᶜ
        ≤ (σ m : Measure ℝ) (Set.Ioi ((n : ℝ) + 1)) := by
      calc (σ m : Measure ℝ) (Set.Icc 0 ((n : ℝ) + 1))ᶜ
          ≤ (σ m : Measure ℝ) (Set.Iio 0 ∪ Set.Ioi ((n : ℝ) + 1)) := measure_mono hsub
        _ ≤ (σ m : Measure ℝ) (Set.Iio 0)
            + (σ m : Measure ℝ) (Set.Ioi ((n : ℝ) + 1)) := measure_union_le _ _
        _ = (σ m : Measure ℝ) (Set.Ioi ((n : ℝ) + 1)) := by rw [hsupp m, zero_add]
    refine le_trans h1 ?_
    have hof : ∀ t ∈ Set.Ioi ((n : ℝ) + 1), ((n : ℝ≥0∞) + 1) ≤ ENNReal.ofReal t := by
      intro t ht
      simp only [Set.mem_Ioi] at ht
      have hcast : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
        rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [← hcast]
      exact ENNReal.ofReal_le_ofReal (le_of_lt ht)
    have h2 : ((n : ℝ≥0∞) + 1) * (σ m : Measure ℝ) (Set.Ioi ((n : ℝ) + 1)) ≤ 1 := by
      calc ((n : ℝ≥0∞) + 1) * (σ m : Measure ℝ) (Set.Ioi ((n : ℝ) + 1))
          = ∫⁻ _ in Set.Ioi ((n : ℝ) + 1), ((n : ℝ≥0∞) + 1) ∂(σ m : Measure ℝ) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ t in Set.Ioi ((n : ℝ) + 1), ENNReal.ofReal t ∂(σ m : Measure ℝ) :=
            lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
              (Filter.Eventually.of_forall fun t ht => hof t ht))
        _ ≤ ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal t ∂(σ m : Measure ℝ) :=
            lintegral_mono_set (Set.Ioi_subset_Ici_self.trans
              (Set.Ici_subset_Ici.2 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)))
        _ ≤ 1 := hfm m
    have h2' : (σ m : Measure ℝ) (Set.Ioi ((n : ℝ) + 1)) * ((n : ℝ≥0∞) + 1) ≤ 1 := by
      rwa [mul_comm] at h2
    rw [← hcoe n]
    exact ENNReal.le_inv_iff_mul_le.mpr h2'
  -- The bounding sequence tends to 0.
  have hu0 : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (ε : ℝ)⁻¹
    refine ⟨N, fun n hn => ?_⟩
    show |(↑(((n : ℝ≥0) + 1)⁻¹) : ℝ) - (↑(0 : ℝ≥0) : ℝ)| < ε
    rw [NNReal.coe_zero, sub_zero, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, abs_of_nonneg (show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity)]
    have hlt : (ε : ℝ)⁻¹ < (n : ℝ) + 1 :=
      lt_of_lt_of_le hN (by exact_mod_cast le_trans hn (Nat.le_succ n))
    calc ((n : ℝ) + 1)⁻¹ < ((ε : ℝ)⁻¹)⁻¹ := inv_strictAnti₀ (inv_pos.mpr hε) hlt
      _ = ε := inv_inv ε
  -- Prokhorov compactness of the mass-bounded, uniformly tight set.
  have hcomp : IsCompact {μ : FiniteMeasure ℝ | μ.mass ≤ 1 ∧
      ∀ n : ℕ, μ (Set.Icc 0 ((n : ℝ) + 1))ᶜ ≤ ((n : ℝ≥0) + 1)⁻¹} :=
    isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
      (K := fun n : ℕ => Set.Icc 0 ((n : ℝ) + 1)) (u := fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹)
      1 hu0 (fun n => isCompact_Icc) (Or.inr (by
        intro a b hab
        show Set.Icc 0 ((a : ℝ) + 1) ⊆ Set.Icc 0 ((b : ℝ) + 1)
        apply Set.Icc_subset_Icc le_rfl
        have h2 : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith))
  -- Every σ m lies in the compact set.
  have hmem : ∀ m, σ m ∈ {μ : FiniteMeasure ℝ | μ.mass ≤ 1 ∧
      ∀ n : ℕ, μ (Set.Icc 0 ((n : ℝ) + 1))ᶜ ≤ ((n : ℝ≥0) + 1)⁻¹} := by
    intro m
    refine ⟨?_, ?_⟩
    · show ((σ m : Measure ℝ) Set.univ).toNNReal ≤ 1
      exact ((ENNReal.toNNReal_le_toNNReal (measure_ne_top (σ m : Measure ℝ) _)
        ENNReal.one_ne_top).mpr (hmass m)).trans_eq ENNReal.toNNReal_one
    · intro n
      show ((σ m : Measure ℝ) (Set.Icc 0 ((n : ℝ) + 1))ᶜ).toNNReal ≤ ((n : ℝ≥0) + 1)⁻¹
      have h4 := ENNReal.toNNReal_mono ENNReal.coe_ne_top (hmarkov m n)
      simpa only [ENNReal.toNNReal_coe] using h4
  obtain ⟨τ, hτ, hcl⟩ := hcomp.exists_mapClusterPt (f := atTop) (u := σ)
    (le_principal_iff.mpr (Filter.eventually_map.mpr
      (Filter.Eventually.of_forall hmem)))
  refine ⟨τ, ?_, hcl⟩
  -- The cluster point inherits the support condition.
  by_contra hne
  have hpos : 0 < ((τ : Measure ℝ) (Set.Iio 0)).toNNReal :=
    ENNReal.toNNReal_pos hne (measure_ne_top (τ : Measure ℝ) _)
  obtain ⟨n, hn⟩ := (hu0.eventually (Iio_mem_nhds hpos)).exists
  have hle : ((τ : Measure ℝ) (Set.Iio 0)).toNNReal
      ≤ ((τ : Measure ℝ) (Set.Icc 0 ((n : ℝ) + 1))ᶜ).toNNReal :=
    (ENNReal.toNNReal_le_toNNReal (measure_ne_top (τ : Measure ℝ) _)
      (measure_ne_top (τ : Measure ℝ) _)).mpr
      (measure_mono (fun t ht h => not_le.mpr ht h.1))
  have hτn : ((τ : Measure ℝ) (Set.Icc 0 ((n : ℝ) + 1))ᶜ).toNNReal
      ≤ ((n : ℝ≥0) + 1)⁻¹ := hτ.2 n
  exact absurd (hle.trans hτn) (not_le_of_gt hn)

