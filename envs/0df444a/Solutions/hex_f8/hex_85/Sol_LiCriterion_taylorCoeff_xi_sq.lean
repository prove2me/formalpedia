-- Prove2me | solution 1 for LiCriterion.taylorCoeff_xi_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:27:02.972628+00:00
-- url     : https://prove2.me/submissions/cfe96071-dd83-47c7-b6d3-d1acd293ace4

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_ad.hex_7c.Def_Lc_XiZeros
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Definitions.hex_f3.hex_68.Def_Hadamard_OrderOne_MultipliableFactors
import Definitions.hex_3c.hex_76.Def_Lc_LiCriterion_MobiusMap
import Definitions.hex_0d.hex_85.Def_Lc_LiCriterion_GenusOne
import Definitions.hex_a4.hex_43.Def_Lc_LiCriterion_Pringsheim
import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Theorems.hex_a4.hex_f9.Thm_LiCriterion_phi_differentiable
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


section
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
namespace LiCriterion
private lemma iteratedDeriv_const_mul_field (n : ℕ) (c : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    iteratedDeriv n (fun z => c * f z) x = c * iteratedDeriv n f x := by
  induction n generalizing x with
  | zero =>
      simp [iteratedDeriv_zero]
  | succ n ih =>
      have ih_fun : iteratedDeriv n (fun z => c * f z) = fun y => c * iteratedDeriv n f y := by
        funext y
        exact ih y
      simp [iteratedDeriv_succ]
end LiCriterion
end

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (n : ℕ) :
    taylorCoeff (fun s : ℂ => (riemannXi s) ^ 2) n = (2 : ℂ) * taylorCoeff riemannXi n := by
  classical
  let g1 : ℂ → ℂ := _root_.logDeriv (phi (fun s : ℂ => (riemannXi s) ^ 2))
  let g2 : ℂ → ℂ := fun z => (2 : ℂ) * _root_.logDeriv (phi riemannXi) z
  have hEqOn : (Metric.ball (0 : ℂ) (1 : ℝ)).EqOn g1 g2 := by
    intro z hz
    have hz' : ‖z‖ < (1 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hdf : DifferentiableAt ℂ (phi riemannXi) z := phi_differentiable xi_entire hz'
    have hpow := logDeriv_fun_pow (f := phi riemannXi) (x := z) hdf 2
    have hphi : phi (fun s : ℂ => riemannXi s ^ 2) = fun x : ℂ => (phi riemannXi x) ^ 2 := by
      funext x
      simp [phi]
    simpa [g1, g2, hphi, LiCriterion.logDeriv, _root_.logDeriv] using hpow
  have hsopen : IsOpen (Metric.ball (0 : ℂ) (1 : ℝ)) := Metric.isOpen_ball
  have hEqIter : iteratedDeriv n g1 0 = iteratedDeriv n g2 0 := by
    have hEqOn' := Set.EqOn.iteratedDeriv_of_isOpen (f := g1) (g := g2)
      (s := Metric.ball (0 : ℂ) (1 : ℝ)) hEqOn hsopen n
    have hmem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 : ℝ) := by
      simp [Metric.mem_ball]
    exact hEqOn' hmem
  have hEqIter' : (deriv^[n] g1) 0 = (deriv^[n] g2) 0 := by
    simpa [iteratedDeriv_eq_iterate] using hEqIter
  have hconst :
      (deriv^[n] g2) 0 = (2 : ℂ) * (deriv^[n] (_root_.logDeriv (phi riemannXi))) 0 := by
    simpa only [g2, iteratedDeriv_eq_iterate] using
      (iteratedDeriv_const_mul_field n (2 : ℂ) (_root_.logDeriv (phi riemannXi)) 0)
  have hlog1 : logDeriv (phi (fun s : ℂ => riemannXi s ^ 2)) = g1 := by rfl
  have hlog2 : logDeriv (phi riemannXi) = _root_.logDeriv (phi riemannXi) := by rfl
  simp [taylorCoeff, hlog1, hlog2, hEqIter', hconst, mul_div_assoc]
end LiCriterion
