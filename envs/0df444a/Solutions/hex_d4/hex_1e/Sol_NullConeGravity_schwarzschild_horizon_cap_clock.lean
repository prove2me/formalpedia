-- Prove2me | solution 1 for NullConeGravity.schwarzschild_horizon_cap_clock
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T07:24:16.674812+00:00
-- url     : https://prove2.me/submissions/e344bb3a-7c1e-4033-a728-fb3b9635023f

import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs
import Theorems.hex_c5.hex_0a.Thm_NullConeGravity_areal_chart_optical_transport
import Theorems.hex_c1.hex_b2.Thm_NullConeGravity_schwarzschild_marginal_cut_expansions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ExactVacuumAtlas ExactVacuumAtlas.Schwarzschild Filter MeasureTheory Set
open scoped BigOperators Interval Topology

private theorem ef_pair (M : ℝ) (x a b : Pt 4) :
    (∑ i, ∑ j, gEF M 1 i j x * a i * b j) =
      -(1 - 2 * M / x 1) * a 0 * b 0 + a 0 * b 1 + a 1 * b 0 +
        (x 1)^2 * a 2 * b 2 + ((x 1)^2 * Real.sin (x 2)^2) * a 3 * b 3 := by
  simp [Fin.sum_univ_four, gEF]

/-- The cap-normalized round clock on the Schwarzschild horizon's future
ingoing cone, in the regular ingoing Eddington–Finkelstein chart. -/
theorem solution {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    (hμ : μ.real univ = 4 * Real.pi) (M ε v θ φ : ℝ) (hM : 0 < M)
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    let R := 2 * M
    let ρ := fun s : ℝ => ε * R + s
    let u := fun w : ℝ => R * w - ε * R
    let x := fun s : ℝ => ![v, ρ s, θ, φ]
    let k : Pt 4 := ![0, 1, 0, 0]
    let n : Pt 4 := ![0, -1, 0, 0]
    let ell := fun s : ℝ => ![1, (1 - 2 * M / ρ s) / 2, 0, 0]
    let screen := fun a : Fin 2 → ℝ => ![0, 0, a 0, a 1]
    let γ := fun a b : Fin 2 → ℝ => a 0 * b 0 + Real.sin θ ^ 2 * a 1 * b 1
    let pair := fun (s : ℝ) (a b : Pt 4) => ∑ i, ∑ j, gEF M 1 i j (x s) * a i * b j
    let A : ℝ := ∫ _ : Y, R^2 ∂μ
    let average := (∫ _ : Y, R * u 1 ∂μ) / (∫ _ : Y, R ∂μ)
    (u ε = 0 ∧ ρ 0 = ε * R ∧ ρ (u 1) = R ∧ ∀ i, k i = -(n i)) ∧
    (∀ w ∈ Icc ε 1,
      let s := u w
      ρ s = R * w ∧
      x s ∈ domEF ∧ pair s k k = 0 ∧ pair s n n = 0 ∧ pair s (ell s) n = -1 ∧
      HasDerivAt ρ 1 s ∧
      (∀ i, HasDerivAt (fun t => x t i) (k i) s ∧
        HasDerivAt (fun _ : ℝ => k i)
          (-(∑ j, ∑ l, christoffel (gEF M 1) (giEF M 1) i j l (x s) * k j * k l)) s) ∧
      (∀ a b : Fin 2 → ℝ,
        pair s k (screen a) = 0 ∧
        pair s (screen a) (screen b) = (ρ s)^2 * γ a b ∧
        HasDerivAt (fun t => pair t (screen a) (screen b) / (ρ t)^2) 0 s)) ∧
    u 1 = R * (∫ _w in ε..(1 : ℝ), (1 : ℝ)) ∧
    u 1 = (1 - ε) * R ∧ A = 4 * Real.pi * R^2 ∧
    average = u 1 ∧ average = (1 - ε) * Real.sqrt (A / (4 * Real.pi)) := by
  intro R ρ u x k n ell screen γ pair A average
  have hR : 0 < R := by dsimp [R]; positivity
  have chart (w : ℝ) : ρ (u w) = R * w := by dsimp [ρ, u]; ring
  have hu0 : u ε = 0 := by dsimp [u]; ring
  have dr (s : ℝ) : HasDerivAt ρ 1 s := (hasDerivAt_id s).const_add (ε * R)
  have screen_pair (s : ℝ) (a b : Fin 2 → ℝ) :
      pair s (screen a) (screen b) = (ρ s)^2 * γ a b := by
    dsimp only [pair]
    rw [ef_pair]
    simp [x, γ, screen]
    ring
  have marginal := NullConeGravity.schwarzschild_marginal_cut_expansions M v θ φ hM hθ hθπ
  have optical := NullConeGravity.areal_chart_optical_transport
    (Y := Unit) ε (fun _ => R) (fun _ => hR)
    (fun _ => ρ) (fun _ _ => 1) (fun _ => u) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ => zero_lt_one)
    (fun _ _ _ => Eventually.of_forall chart)
    (fun _ w _ => (((hasDerivAt_id w).const_mul R).sub_const (ε * R)).differentiableAt)
    (fun _ w _ => dr (u w))
    (fun _ w _ => by simpa using hasDerivAt_const (u w) (1 : ℝ))
    (fun _ _ _ => by simp)
    (fun _ => continuous_const.continuousOn)
    (fun _ _ _ => le_rfl) hε.le
  have hclock : u 1 = R * (∫ _w in ε..(1 : ℝ), (1 : ℝ)) := by
    simpa [hu0] using (optical () 1 ⟨hε₁.le, le_rfl⟩).2.2.2
  have hlen : u 1 = (1 - ε) * R := by
    rw [hclock, intervalIntegral.integral_const]
    simp [mul_comm]
  have hA : A = 4 * Real.pi * R^2 := by
    simp [A, integral_const, hμ, smul_eq_mul]
  have hround : average = u 1 := by
    simp only [average, integral_const, hμ, smul_eq_mul]
    have hπ : 0 < 4 * Real.pi := by positivity
    field_simp [hπ.ne', hR.ne']
  have hsqrt : Real.sqrt (A / (4 * Real.pi)) = R := by
    have hπ : 0 < 4 * Real.pi := by positivity
    rw [hA, mul_comm (4 * Real.pi), mul_div_cancel_right₀ _ hπ.ne', Real.sqrt_sq hR.le]
  refine ⟨⟨hu0, by simp [ρ], by simpa using chart 1, ?_⟩, ?_, hclock, hlen, hA,
    hround, by rw [hround, hlen, hsqrt]⟩
  · intro i
    fin_cases i <;> simp [k, n]
  · intro w hw
    let s := u w
    have hr : 0 < ρ s := by
      rw [chart w]
      exact mul_pos hR (hε.trans_le hw.1)
    obtain ⟨hdom, ⟨_, hn, hnorm⟩, _, _, _, _, hΓ⟩ := marginal.1 (ρ s) hr
    refine ⟨chart w, hdom, ?_, hn, hnorm, dr s, ?_, ?_⟩
    · dsimp only [pair]
      rw [ef_pair]
      simp [x, k]
    · intro i
      have hacc :
          (∑ j, ∑ l, christoffel (gEF M 1) (giEF M 1) i j l (x s) * k j * k l) = 0 := by
        have hradial : christoffel (gEF M 1) (giEF M 1) i 1 1 (x s) = 0 := hΓ i
        simp [Fin.sum_univ_four, k, hradial]
      rw [hacc, neg_zero]
      fin_cases i
      · exact ⟨hasDerivAt_const s v, hasDerivAt_const s 0⟩
      · exact ⟨dr s, hasDerivAt_const s 1⟩
      · exact ⟨hasDerivAt_const s θ, hasDerivAt_const s 0⟩
      · exact ⟨hasDerivAt_const s φ, hasDerivAt_const s 0⟩
    · intro a b
      refine ⟨?_, screen_pair s a b, ?_⟩
      · dsimp only [pair]
        rw [ef_pair]
        simp [x, k, screen]
      · have hnear : ∀ᶠ t in 𝓝 s, 0 < ρ t := by
          have hcont : Continuous ρ := continuous_const.add continuous_id
          apply (isOpen_Ioi.preimage hcont).mem_nhds
          exact hr
        apply (hasDerivAt_const s (γ a b)).congr_of_eventuallyEq
        filter_upwards [hnear] with t ht
        rw [screen_pair, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne')]

#print axioms solution

