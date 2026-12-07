-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.exponentialHorizonRaceEvents
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-06T09:38:12.786098+00:00
-- url     : https://prove2.me/submissions/b34d2cc3-404d-4988-8a5c-57da87a2c27a

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal NNReal

/-- Independent exponential horizon and finite-passage race: the horizon
`τ` has no finite atoms and tail `exp (-q s)`. Then (i) the event that the
horizon is finite and ties the independent passage has product measure zero,
and (ii) the horizon precedes the passage with zero probability exactly when
the passage is immediate almost surely. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M]
    (q : ℝ) (hq : 0 < q) (hM : ∀ s : ℝ≥0, M (Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ))))
    (hAtom : ∀ s : ℝ≥0, M {(s : WithTop ℝ≥0)} = 0)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) :
    μ.prod M {p : Ω × WithTop ℝ≥0 | τ p.1 ≠ ⊤ ∧ τ p.1 = p.2} = 0 ∧
    (μ.prod M {p : Ω × WithTop ℝ≥0 | p.2 ≤ τ p.1} = 0 ↔
       ∀ᵐ w ∂μ, τ w = 0) := by
  have hτfst : Measurable fun p : Ω × WithTop ℝ≥0 => τ p.1 := hτ.comp measurable_fst
  -- Measurability of both events.
  have hS_meas : MeasurableSet {p : Ω × WithTop ℝ≥0 | τ p.1 ≠ ⊤ ∧ τ p.1 = p.2} := by
    have h1 : MeasurableSet {p : Ω × WithTop ℝ≥0 | τ p.1 ≠ ⊤} := by measurability
    have h2 : MeasurableSet {p : Ω × WithTop ℝ≥0 | τ p.1 = p.2} :=
      measurableSet_eq_fun hτfst measurable_snd
    exact h1.inter h2
  have hT_meas : MeasurableSet {p : Ω × WithTop ℝ≥0 | p.2 ≤ τ p.1} :=
    measurableSet_le measurable_snd hτfst
  -- (i) The tie event: every fibre measure vanishes because `M` has no atoms.
  have hS_fib : ∀ ω : Ω,
      M (Prod.mk ω ⁻¹' {p : Ω × WithTop ℝ≥0 | τ p.1 ≠ ⊤ ∧ τ p.1 = p.2}) = 0 := by
    intro ω
    have hpre : Prod.mk ω ⁻¹' {p : Ω × WithTop ℝ≥0 | τ p.1 ≠ ⊤ ∧ τ p.1 = p.2}
        = {y : WithTop ℝ≥0 | τ ω ≠ ⊤ ∧ τ ω = y} := rfl
    rw [hpre]
    by_cases h : τ ω = ⊤
    · simp [h]
    · have hset : {y : WithTop ℝ≥0 | τ ω ≠ ⊤ ∧ τ ω = y} = {(τ ω)} := by
        ext y
        simp only [mem_setOf_eq, mem_singleton_iff]
        constructor
        · rintro ⟨-, hy⟩; exact hy.symm
        · rintro rfl; exact ⟨h, rfl⟩
      rw [hset]
      have hcoe : (τ ω) = (((τ ω).untop h : ℝ≥0) : WithTop ℝ≥0) :=
        (WithTop.coe_untop (τ ω) h).symm
      rw [hcoe]
      exact hAtom _
  have hS_prod : μ.prod M {p : Ω × WithTop ℝ≥0 | τ p.1 ≠ ⊤ ∧ τ p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hS_meas]
    simp only [hS_fib, lintegral_zero]
  -- Value of the fibre measure at the top.
  have hIic_top : M (Iic (⊤ : WithTop ℝ≥0)) = (1 : ℝ≥0∞) := by
    rw [Iic_top]
    exact measure_univ
  -- Key pointwise characterization: a lower interval has zero `M`-measure iff its
  -- right endpoint is `0`.
  have hzero_iff : ∀ x : WithTop ℝ≥0, M (Iic x) = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro hx
      by_cases htop : x = ⊤
      · rw [htop, hIic_top] at hx
        exact absurd hx one_ne_zero
      · have hxcoe : x = (((x.untop htop : ℝ≥0)) : WithTop ℝ≥0) :=
          (WithTop.coe_untop x htop).symm
        have hx' : M (Iic (((x.untop htop : ℝ≥0)) : WithTop ℝ≥0)) = 0 := by
          rw [← hxcoe]
          exact hx
        set t : ℝ≥0 := x.untop htop with ht_def
        -- `Iic t` and `Ioi t` partition the space, so `M (Ioi t) = 1`.
        have hsum : M (Iic (t : WithTop ℝ≥0)) + M (Ioi (t : WithTop ℝ≥0)) = 1 := by
          have hc := measure_add_measure_compl (μ := M) (s := Iic (t : WithTop ℝ≥0))
            measurableSet_Iic
          rwa [compl_Iic, measure_univ] at hc
        rw [hx', zero_add] at hsum
        have h1 : ENNReal.ofReal (Real.exp (-q * (t : ℝ))) = 1 := by
          rw [← hM t]
          exact hsum
        have h2 : Real.exp (-q * (t : ℝ)) = 1 := ENNReal.ofReal_eq_one.mp h1
        have h3 : -q * (t : ℝ) = 0 := (Real.exp_eq_one_iff _).mp h2
        have h3' : q * (t : ℝ) = 0 := by simpa using h3
        have ht0 : (t : ℝ) = 0 := by
          rcases mul_eq_zero.mp h3' with h | h
          · exact absurd h hq.ne'
          · exact h
        have ht0' : t = 0 := NNReal.coe_eq_zero.mp ht0
        rw [hxcoe, ht0']
        simp
    · intro hx
      subst hx
      have h : Iic (0 : WithTop ℝ≥0) = {(0 : WithTop ℝ≥0)} := by
        ext y
        simp
      rw [h]
      simpa using hAtom 0
  -- (ii) The fibre of the passage event is `Iic (τ ω)`.
  have hT_fib : ∀ ω : Ω,
      M (Prod.mk ω ⁻¹' {p : Ω × WithTop ℝ≥0 | p.2 ≤ τ p.1}) = M (Iic (τ ω)) := by
    intro ω
    rfl
  have hf_meas : Measurable fun ω : Ω => M (Iic (τ ω)) := by
    have h := measurable_measure_prodMk_left (ν := M) hT_meas
    simpa only [hT_fib] using h
  have hT_prod : (μ.prod M) {p : Ω × WithTop ℝ≥0 | p.2 ≤ τ p.1}
      = ∫⁻ ω, M (Iic (τ ω)) ∂μ := by
    rw [Measure.prod_apply hT_meas]
    simp only [hT_fib]
  have hT_iff : (μ.prod M) {p : Ω × WithTop ℝ≥0 | p.2 ≤ τ p.1} = 0 ↔
      ∀ᵐ w ∂μ, τ w = 0 := by
    rw [hT_prod, lintegral_eq_zero_iff hf_meas]
    constructor
    · intro h
      filter_upwards [h] with ω hω
      exact (hzero_iff (τ ω)).mp hω
    · intro h
      filter_upwards [h] with ω hω
      exact (hzero_iff (τ ω)).mpr hω
  exact ⟨hS_prod, hT_iff⟩
