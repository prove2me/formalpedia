-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.harris_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:10:46.08316+00:00
-- url     : https://prove2.me/submissions/f772312b-cc8e-4b12-b666-884fdb2da4b9

import Mathlib


open MeasureTheory

namespace Harris

variable {S : Type*} [MeasurableSpace S]

/-- Hairer–Mattingly, Lemma 2.1: a function with `|φ x − φ y| ≤ 2 + βV x + βV y` can be shifted
by a constant into `|φ + c| ≤ 1 + βV`. -/
lemma shift_const (V φ : S → ℝ) (β : ℝ) (h : ∀ x y, |φ x - φ y| ≤ 2 + β * V x + β * V y) :
    ∃ c : ℝ, ∀ x, |φ x + c| ≤ 1 + β * V x := by
  rcases isEmpty_or_nonempty S with hS | hne
  · exact ⟨0, fun x => (IsEmpty.false x).elim⟩
  obtain ⟨x0⟩ := hne
  haveI : Nonempty S := ⟨x0⟩
  set L : S → ℝ := fun x => -1 - β * V x - φ x
  set U : S → ℝ := fun y => 1 + β * V y - φ y
  have hLU : ∀ x y, L x ≤ U y := by
    intro x y
    have := (abs_le.1 (h y x)).2
    simp only [L, U]; linarith
  have hbdd : BddAbove (Set.range L) := ⟨U x0, by rintro _ ⟨x, rfl⟩; exact hLU x x0⟩
  refine ⟨⨆ x, L x, fun x => abs_le.2 ⟨?_, ?_⟩⟩
  · have : L x ≤ ⨆ x, L x := le_ciSup hbdd x
    simp only [L] at this; linarith
  · have : (⨆ x, L x) ≤ U x := ciSup_le fun x' => hLU x' x
    simp only [U] at this; linarith

/-- The decreasing ratio used in the large-`V` case. -/
lemma ratio_le (γ₀ s R : ℝ) (hγ₀ : γ₀ ≤ 1) (hR : 0 ≤ R) (hs : R ≤ s) :
    2 + γ₀ * s ≤ (2 + γ₀ * R) / (2 + R) * (2 + s) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

end Harris


open MeasureTheory
open scoped ENNReal

namespace Harris

variable {S : Type*} [MeasurableSpace S]

/-- Bound on `|∫ ψ dρ|` for `|ψ| ≤ 1 + βV`. -/
lemma int_bound (ρ : Measure S) [IsFiniteMeasure ρ] (V ψ : S → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (hVi : Integrable V ρ) (hψm : AEStronglyMeasurable ψ ρ)
    (hψ : ∀ x, |ψ x| ≤ 1 + β * V x) :
    |∫ x, ψ x ∂ρ| ≤ ρ.real Set.univ + β * ∫ x, V x ∂ρ := by
  have hint : Integrable (fun x => 1 + β * V x) ρ := (integrable_const 1).add (hVi.const_mul β)
  calc |∫ x, ψ x ∂ρ| = ‖∫ x, ψ x ∂ρ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖ψ x‖ ∂ρ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (1 + β * V x) ∂ρ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint
          (Filter.Eventually.of_forall fun x => ?_)
        simpa [Real.norm_eq_abs] using hψ x
    _ = ρ.real Set.univ + β * ∫ x, V x ∂ρ := by
        rw [integral_add (integrable_const 1) (hVi.const_mul β), integral_const, integral_const_mul]
        simp

theorem harris_proof (κ : S → Measure S) [∀ x, IsProbabilityMeasure (κ x)] (V : S → ℝ)
    (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x) (γ K : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 < K)
    (hVint : ∀ x, Integrable V (κ x)) (hlyap : ∀ x, ∫ y, V y ∂κ x ≤ γ * V x + K)
    (α R : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hR : 2 * K / (1 - γ) < R)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ κ x) :
    ∃ ab β : ℝ, 0 < β ∧ 0 ≤ ab ∧ ab < 1 ∧ ∀ φ : S → ℝ, Measurable φ →
      (∀ x y, |φ x - φ y| ≤ 2 + β * V x + β * V y) →
      ∀ x y, |∫ z, φ z ∂κ x - ∫ z, φ z ∂κ y| ≤ ab * (2 + β * V x + β * V y) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hKR : 2 * K / R < 1 - γ := by
    rw [div_lt_iff₀ hR0]; rw [div_lt_iff₀ h1γ] at hR; linarith
  set γ₀ := (γ + 2 * K / R + 1) / 2 with hγ₀
  have hγ₀1 : γ₀ < 1 := by rw [hγ₀]; linarith
  have hγγ₀ : 2 * K ≤ (γ₀ - γ) * R := by
    have : 2 * K / R ≤ γ₀ - γ := by rw [hγ₀]; linarith
    rwa [div_le_iff₀ hR0] at this
  set β := α / 2 / K with hβdef
  have hβ : 0 < β := by positivity
  have hβK : β * K = α / 2 := by rw [hβdef]; field_simp
  set a1 := (2 + γ₀ * (β * R)) / (2 + β * R) with ha1
  set a2 := max (1 - α / 2) γ with ha2
  have ha1lt : a1 < 1 := by
    rw [ha1, div_lt_one (by positivity)]
    have : γ₀ * (β * R) < β * R := by
      have : 0 < β * R := by positivity
      nlinarith
    linarith
  have ha1nn : 0 ≤ a1 := by
    rw [ha1]; apply div_nonneg _ (by positivity)
    have hd := div_nonneg (by linarith : (0:ℝ) ≤ 2 * K) hR0.le
    have : 0 ≤ γ₀ := by simp only [hγ₀]; linarith
    positivity
  have ha2lt : a2 < 1 := max_lt (by linarith) hγ1
  refine ⟨max a1 a2, β, hβ, le_trans ha1nn (le_max_left _ _), max_lt ha1lt ha2lt, ?_⟩
  intro φ hφ hdiff x y
  obtain ⟨c, hc⟩ := shift_const V φ β hdiff
  set ψ : S → ℝ := fun z => φ z + c with hψ
  have hψm : Measurable ψ := hφ.add measurable_const
  have hψint : ∀ (ρ : Measure S), IsFiniteMeasure ρ → Integrable V ρ → Integrable ψ ρ := by
    intro ρ _ hVi
    refine Integrable.mono' ((integrable_const 1).add (hVi.const_mul β))
      hψm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    simpa [Real.norm_eq_abs] using hc z
  have hshift : ∀ z, ∫ w, φ w ∂κ z = ∫ w, ψ w ∂κ z - c := by
    intro z
    have hφi : Integrable φ (κ z) := by
      have := (hψint (κ z) inferInstance (hVint z)).sub (integrable_const c)
      have e : φ = (fun w => ψ w) - fun _ => c := by funext w; simp [hψ]
      rw [e]; exact this
    rw [hψ, integral_add hφi (integrable_const c)]
    simp
  rw [hshift x, hshift y, sub_sub_sub_cancel_right]
  have hVx := hV0 x
  have hVy := hV0 y
  rcases le_or_gt R (V x + V y) with hbig | hsmall
  · -- large `V`: use the Lyapunov bound
    have bx := int_bound (κ x) V ψ β hβ.le (hVint x) hψm.aestronglyMeasurable hc
    have by' := int_bound (κ y) V ψ β hβ.le (hVint y) hψm.aestronglyMeasurable hc
    simp only [probReal_univ] at bx by'
    have lx := hlyap x
    have ly := hlyap y
    have h1 : |∫ z, ψ z ∂κ x - ∫ z, ψ z ∂κ y| ≤ 2 + β * γ * (V x + V y) + 2 * (β * K) := by
      have := abs_sub (∫ z, ψ z ∂κ x) (∫ z, ψ z ∂κ y)
      have e1 : β * ∫ z, V z ∂κ x ≤ β * (γ * V x + K) := mul_le_mul_of_nonneg_left lx hβ.le
      have e2 : β * ∫ z, V z ∂κ y ≤ β * (γ * V y + K) := mul_le_mul_of_nonneg_left ly hβ.le
      nlinarith
    have h2 : 2 + β * γ * (V x + V y) + 2 * (β * K) ≤ 2 + γ₀ * (β * (V x + V y)) := by
      have : β * (2 * K) ≤ β * ((γ₀ - γ) * (V x + V y)) := by
        apply mul_le_mul_of_nonneg_left _ hβ.le
        exact hγγ₀.trans (mul_le_mul_of_nonneg_left hbig (by have := div_nonneg (by linarith : (0:ℝ) ≤ 2 * K) hR0.le; rw [hγ₀]; linarith))
      nlinarith
    have h3 := ratio_le γ₀ (β * (V x + V y)) (β * R) hγ₀1.le (by positivity)
      (mul_le_mul_of_nonneg_left hbig hβ.le)
    calc |∫ z, ψ z ∂κ x - ∫ z, ψ z ∂κ y| ≤ a1 * (2 + β * (V x + V y)) := by
          rw [ha1]; linarith
      _ ≤ max a1 a2 * (2 + β * V x + β * V y) := by
          rw [show 2 + β * (V x + V y) = 2 + β * V x + β * V y by ring]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- small `V`: use the minorization
    have hxR : V x ≤ R := by linarith
    have hyR : V y ≤ R := by linarith
    set αν := ENNReal.ofReal α • ν with hαν
    have : IsFiniteMeasure αν := by
      constructor
      rw [hαν, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top
    have split : ∀ z, V z ≤ R → ∫ w, ψ w ∂κ z = ∫ w, ψ w ∂(κ z - αν) + ∫ w, ψ w ∂αν := by
      intro z hz
      have hle := hmin z hz
      have hdec : κ z - αν + αν = κ z := Measure.sub_add_cancel_of_le hle
      conv_lhs => rw [← hdec]
      exact integral_add_measure
        (hψint _ inferInstance ((hVint z).mono_measure Measure.sub_le))
        (hψint _ inferInstance ((hVint z).mono_measure hle))
    have resid : ∀ z, V z ≤ R →
        |∫ w, ψ w ∂(κ z - αν)| ≤ (1 - α) + β * (γ * V z + K) := by
      intro z hz
      have hle := hmin z hz
      have hb := int_bound (κ z - αν) V ψ β hβ.le ((hVint z).mono_measure Measure.sub_le)
        hψm.aestronglyMeasurable hc
      have hmass : (κ z - αν).real Set.univ = 1 - α := by
        rw [measureReal_def, Measure.sub_apply MeasurableSet.univ hle, hαν,
          Measure.smul_apply, measure_univ (μ := ν), smul_eq_mul, mul_one, measure_univ,
          ENNReal.toReal_sub_of_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα1.le)
            ENNReal.one_ne_top]
        simp [hα0.le]
      have hVle : ∫ w, V w ∂(κ z - αν) ≤ ∫ w, V w ∂κ z :=
        integral_mono_measure Measure.sub_le (Filter.Eventually.of_forall hV0) (hVint z)
      have := hlyap z
      rw [hmass] at hb
      nlinarith
    rw [split x hxR, split y hyR, add_sub_add_right_eq_sub]
    have rx := resid x hxR
    have ry := resid y hyR
    have h1 : |∫ w, ψ w ∂(κ x - αν) - ∫ w, ψ w ∂(κ y - αν)| ≤
        2 * (1 - α / 2) + β * γ * (V x + V y) := by
      have := abs_sub (∫ w, ψ w ∂(κ x - αν)) (∫ w, ψ w ∂(κ y - αν))
      nlinarith
    have h2 : 2 * (1 - α / 2) + β * γ * (V x + V y) ≤ a2 * (2 + β * V x + β * V y) := by
      have e1 : 1 - α / 2 ≤ a2 := le_max_left _ _
      have e2 : γ ≤ a2 := le_max_right _ _
      have : 0 ≤ β * (V x + V y) := by positivity
      nlinarith
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

end Harris

open MeasureTheory
open scoped ENNReal

theorem solution {S : Type*} [MeasurableSpace S] (κ : S → Measure S)
    [∀ x, IsProbabilityMeasure (κ x)] (V : S → ℝ) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (γ K : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 < K)
    (hVint : ∀ x, Integrable V (κ x)) (hlyap : ∀ x, ∫ y, V y ∂κ x ≤ γ * V x + K)
    (α R : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hR : 2 * K / (1 - γ) < R)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ κ x) :
    ∃ ab β : ℝ, 0 < β ∧ 0 ≤ ab ∧ ab < 1 ∧ ∀ φ : S → ℝ, Measurable φ →
      (∀ x y, |φ x - φ y| ≤ 2 + β * V x + β * V y) →
      ∀ x y, |∫ z, φ z ∂κ x - ∫ z, φ z ∂κ y| ≤ ab * (2 + β * V x + β * V y) :=
  Harris.harris_proof κ V hVm hV0 γ K hγ0 hγ1 hK hVint hlyap α R hα0 hα1 hR ν hmin
