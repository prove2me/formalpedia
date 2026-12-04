-- Prove2me | solution 1 for AddLogReg.Discrete.second_order_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:37:54.6147+00:00
-- url     : https://prove2.me/submissions/5c2d2470-9e87-44c6-9221-ee94da118a31

import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_98.hex_63.Def_AddLogReg_Discrete_Setting

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

private lemma integralBool (κ : Measure Bool) [IsFiniteMeasure κ] (h : Bool → ℝ) :
    ∫ b, h b ∂κ = κ.real {true} * h true + κ.real {false} * h false := by
  rw [integral_fintype Integrable.of_finite]
  simp

open AddLogReg.Discrete in
theorem solution {X : Type*} [MeasurableSpace X]
    (ν : Measure (X × Bool)) [IsProbabilityMeasure ν] (F : X → ℝ) (x : X) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    let g : ℝ → ℝ := fun c => AddLogReg.ExpCrit.wCondExp ν F (fun _ b => Real.exp (-(c * AddLogReg.ExpCrit.sgn b * s))) x
    let g' : ℝ → ℝ := fun c =>
      -AddLogReg.ExpCrit.wCondExp ν F (fun _ b => AddLogReg.ExpCrit.sgn b * s * Real.exp (-(c * AddLogReg.ExpCrit.sgn b * s))) x
    g 0 = 1 ∧ (∀ c : ℝ, HasDerivAt g (g' c) c) ∧
      g' 0 = -AddLogReg.ExpCrit.wCondExp ν F (fun _ b => AddLogReg.ExpCrit.sgn b * s) x ∧ HasDerivAt g' 1 0 ∧
      ∀ c : ℝ,
        AddLogReg.ExpCrit.wCondExp ν F (fun _ b => 1 - AddLogReg.ExpCrit.sgn b * c * s + c ^ 2 * AddLogReg.ExpCrit.sgn b ^ 2 * s ^ 2 / 2) x =
            AddLogReg.ExpCrit.wCondExp ν F (fun _ b => 1 - AddLogReg.ExpCrit.sgn b * c * s + c ^ 2 / 2) x ∧
          AddLogReg.ExpCrit.wCondExp ν F (fun _ b => 1 - AddLogReg.ExpCrit.sgn b * c * s + c ^ 2 / 2) x =
            g 0 + g' 0 * c + 1 * c ^ 2 / 2 := by
  intro g g'
  let p := (ν.condKernel x).real {true}
  let q := (ν.condKernel x).real {false}
  have hp : 0 ≤ p := measureReal_nonneg
  have hq : 0 ≤ q := measureReal_nonneg
  have hpq : p + q = 1 := by
    have h := integralBool (ν.condKernel x) (fun _ => (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    exact h.symm
  let A := p * Real.exp (-(F x))
  let B := q * Real.exp (F x)
  have hD : 0 < A + B := by
    by_cases hpz : p = 0
    · have hq1 : q = 1 := by linarith
      simpa [A, B, hpz, hq1] using Real.exp_pos (F x)
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hp (Ne.symm hpz)) (Real.exp_pos _))
        (mul_nonneg hq (Real.exp_pos _).le)
  let P := A / (A + B)
  let Q := B / (A + B)
  have hPQ : P + Q = 1 := by
    change A / (A + B) + B / (A + B) = 1
    rw [← add_div, div_self hD.ne']
  have mean (h : X → Bool → ℝ) : AddLogReg.ExpCrit.wCondExp ν F h x = P * h x true + Q * h x false := by
    simp only [AddLogReg.ExpCrit.wCondExp, integralBool, AddLogReg.ExpCrit.sgn, one_mul,
      neg_one_mul, neg_neg]
    change (p * (Real.exp (-(F x)) * h x true) + q * (Real.exp (F x) * h x false)) / (A + B) = _
    dsimp only [P, Q, A, B]
    ring
  have hg : g = fun c => P * Real.exp (-(c * s)) + Q * Real.exp (c * s) := by
    funext c
    simp [g, mean, AddLogReg.ExpCrit.sgn]
  have hg' : g' = fun c => -(P * s) * Real.exp (-(c * s)) + Q * s * Real.exp (c * s) := by
    funext c
    simp [g', mean, AddLogReg.ExpCrit.sgn]
    ring
  have dm (c : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-(t * s)))
      (Real.exp (-(c * s)) * (-s)) c :=
    ((hasDerivAt_mul_const (x := c) s).neg).exp
  have dp (c : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (t * s)) (Real.exp (c * s) * s) c :=
    (hasDerivAt_mul_const (x := c) s).exp
  have hg0 : g 0 = 1 := by simpa [hg] using hPQ
  have hg'0 : g' 0 = -(P * s) + Q * s := by simp [hg']
  refine ⟨hg0, ?_, ?_, ?_, ?_⟩
  · intro c
    rw [hg, hg']
    exact (((dm c).const_mul P).add ((dp c).const_mul Q)).congr_deriv (by ring)
  · rw [hg'0, mean]
    simp [AddLogReg.ExpCrit.sgn]
    ring
  · rw [hg']
    apply (((dm 0).const_mul (-(P * s))).add ((dp 0).const_mul (Q * s))).congr_deriv
    rcases hs with rfl | rfl <;> simpa using hPQ
  · intro c
    constructor
    · have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      simp [mean, AddLogReg.ExpCrit.sgn, hs2]
    · rw [hg0, hg'0, mean]
      simp only [AddLogReg.ExpCrit.sgn, one_mul, neg_one_mul]
      linear_combination (1 + c ^ 2 / 2) * hPQ
