-- Prove2me | solution 1 for LiCriterion.taylorCoeff_singleLinearFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:24.087231+00:00
-- url     : https://prove2.me/submissions/54a194a3-e9d8-4e9c-81cf-4a8702af1713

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
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_85.hex_18.Thm_LiCriterion_NontrivialZero_ne_one
import Theorems.hex_91.hex_77.Thm_LiCriterion_phi_eq
import Theorems.hex_7d.hex_a2.Thm_LiCriterion_taylorCoeff_finite_Li
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution (ρ : NontrivialZero) (n : ℕ) :
    taylorCoeff (fun s : ℂ => 1 - s / ρ.val) n = liSummand n ρ := by
  let S : Finset ℂ := {ρ.val}
  have hS0 : (0 : ℂ) ∉ S := by
    have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
    simpa [S, eq_comm] using hρ0
  have hS1 : ∀ x ∈ S, x ≠ (1 : ℂ) := by
    intro x hx
    have hx' : x = ρ.val := by
      simpa [S] using hx
    subst hx'
    exact NontrivialZero.ne_one ρ
  have hphiS :
      phi (fun s : ℂ => ∏ x ∈ S, (1 - s / x))
        =
      (fun z : ℂ => ∏ x ∈ S, (1 + -((1 + -z)⁻¹ / x))) := by
    funext z
    simp [phi, one_div, sub_eq_add_neg]
  have hfin :
      taylorCoeff (fun s : ℂ => ∏ x ∈ S, (1 - s / x)) n
        = ∑ x ∈ S, (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))) := by
    have h :=
      taylorCoeff_finite_Li (S := S) hS0 n (by
        intro x hx
        exact hS1 x hx)
    simpa [taylorCoeff, hphiS, sub_eq_add_neg, phi_eq] using h
  have hprod : (fun s : ℂ => 1 - s / ρ.val) = fun s : ℂ => ∏ x ∈ S, (1 - s / x) := by
    funext s
    simp [S]
  calc
    taylorCoeff (fun s : ℂ => 1 - s / ρ.val) n
        = taylorCoeff (fun s : ℂ => ∏ x ∈ S, (1 - s / x)) n := by
            simpa using congrArg (fun g : ℂ → ℂ => taylorCoeff g n) hprod
    _ = ∑ x ∈ S, (1 - (1 - 1 / x) ^ (-(n + 1 : ℤ))) := hfin
    _ = liSummand n ρ := by
          simp [S, liSummand]
end LiCriterion
