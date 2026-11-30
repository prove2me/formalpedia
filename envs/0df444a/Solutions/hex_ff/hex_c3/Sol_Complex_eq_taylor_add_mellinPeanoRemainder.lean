-- Prove2me | solution 1 for Complex.eq_taylor_add_mellinPeanoRemainder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:47.791517+00:00
-- url     : https://prove2.me/submissions/446f25aa-7680-43ec-9797-40eb4a1f61c5

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {N : ℕ} (hN : 0 < N) {a : ℝ}
    {K : ℝ → ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) a) :
    K t = taylorWithinEval K (N - 1) (Icc 0 a) 0 t +
      (t ^ N : ℝ) • mellinPeanoRemainder N a K t := by
  by_cases ht0 : t = 0
  · subst t
    rw [taylorWithinEval_self, mellinPeanoRemainder, if_pos rfl]
    simp [zero_pow hN.ne']
  · simp only [mellinPeanoRemainder, ht0, ↓reduceIte]
    have hne : t ^ N ≠ 0 := pow_ne_zero N ht0
    rw [← smul_assoc, smul_eq_mul, mul_inv_cancel₀ hne, one_smul]
    abel
end Complex
