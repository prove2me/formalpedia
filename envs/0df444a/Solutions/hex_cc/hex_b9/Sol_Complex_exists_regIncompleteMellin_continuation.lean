-- Prove2me | solution 1 for Complex.exists_regIncompleteMellin_continuation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:37:23.178284+00:00
-- url     : https://prove2.me/submissions/cc38048b-b477-4faf-a9c7-c8bb2cb9354a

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
public import Theorems.hex_8c.hex_95.Thm_Complex_continuousOn_mellinPeanoRemainder
public import Theorems.hex_55.hex_87.Thm_Complex_analyticOn_regIncompleteMellin
public import Theorems.hex_23.hex_26.Thm_Complex_regIncompleteMellin_eq_taylor_peano

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {N : ℕ} {a : ℝ} (ha : 0 < a) (_ha1 : a ≤ 1)
    {K : ℝ → ℂ} (hK : ContDiffOn ℝ N K (Icc 0 a)) :
    ∃ Φ : ℂ → ℂ,
      AnalyticOn ℂ Φ {α : ℂ | -(N : ℝ) < α.re} ∧
        Set.EqOn Φ (fun α => regIncompleteMellin α a K) {α : ℂ | 0 < α.re} := by
  cases N with
  | zero =>
      refine ⟨fun α => regIncompleteMellin α a K, ?_, fun _ _ => rfl⟩
      convert analyticOn_regIncompleteMellin ha hK.continuousOn
      simp
  | succ n =>
      have hN : 0 < n + 1 := Nat.succ_pos _
      have hψ : ContinuousOn (mellinPeanoRemainder (n + 1) a K) (Icc 0 a) :=
        continuousOn_mellinPeanoRemainder hN ha (by simpa using hK)
      let Φ : ℂ → ℂ := fun α =>
        (∑ k ∈ Finset.range (n + 1),
          ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc 0 a) 0) *
            ((a : ℂ) ^ (α + k) * (ascPochhammer ℂ k).eval α * (Gamma (α + k + 1))⁻¹)) +
          (ascPochhammer ℂ (n + 1)).eval α *
            regIncompleteMellin (α + (n + 1 : ℕ)) a (mellinPeanoRemainder (n + 1) a K)
      refine ⟨Φ, ?_, ?_⟩
      · have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
        have hTdiff : Differentiable ℂ
            (fun α : ℂ => ∑ k ∈ Finset.range (n + 1),
              ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc (0 : ℝ) a) 0) *
                ((a : ℂ) ^ (α + k) * Polynomial.eval α (ascPochhammer ℂ k) *
                  (Gamma (α + k + 1))⁻¹)) := by
          refine Differentiable.fun_sum fun k _ => ?_
          intro α
          have hcpow : DifferentiableAt ℂ (fun β : ℂ => (a : ℂ) ^ (β + k)) α :=
            ((differentiable_id.add (differentiable_const _)).const_cpow (Or.inl ha0)) α
          have hP : DifferentiableAt ℂ (fun β : ℂ => Polynomial.eval β (ascPochhammer ℂ k)) α :=
            (ascPochhammer ℂ k).differentiable α
          have hG : DifferentiableAt ℂ (fun β : ℂ => (Gamma (β + k + 1))⁻¹) α :=
            (Complex.differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ
              (fun β : ℂ => β + k + 1))) α
          exact ((hcpow.mul hP).mul hG).const_mul _
        have hT : AnalyticOn ℂ
            (fun α : ℂ => ∑ k ∈ Finset.range (n + 1),
              ((k.factorial : ℂ)⁻¹ * iteratedDerivWithin k K (Icc (0 : ℝ) a) 0) *
                ((a : ℂ) ^ (α + k) * Polynomial.eval α (ascPochhammer ℂ k) *
                  (Gamma (α + k + 1))⁻¹))
            Set.univ :=
          (analyticOn_univ_iff_differentiable).mpr hTdiff
        have hP : AnalyticOn ℂ (fun α : ℂ => (ascPochhammer ℂ (n + 1)).eval α) Set.univ :=
          AnalyticOn.eval_polynomial (ascPochhammer ℂ (n + 1))
        have hM := analyticOn_regIncompleteMellin ha hψ
        have hshift : AnalyticOn ℂ (fun α : ℂ => α + (n + 1 : ℕ))
            {α | -((n + 1 : ℕ) : ℝ) < α.re} :=
          (analyticOn_id.add analyticOn_const).mono (subset_univ _)
        have hMs : AnalyticOn ℂ
            (fun α =>
              regIncompleteMellin (α + (n + 1 : ℕ)) a (mellinPeanoRemainder (n + 1) a K))
            {α | -((n + 1 : ℕ) : ℝ) < α.re} :=
          hM.comp hshift fun α hα => by
            change 0 < (α + (n + 1 : ℕ)).re
            have : -((n + 1 : ℕ) : ℝ) < α.re := hα
            simp only [add_re, natCast_re]
            linarith
        exact (hT.mono (subset_univ _)).add ((hP.mono (subset_univ _)).mul hMs)
      · intro α hα
        dsimp [Φ]
        exact (regIncompleteMellin_eq_taylor_peano (N := n + 1) hN ha hK hα).symm
end Complex
