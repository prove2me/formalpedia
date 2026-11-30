-- Prove2me | solution 1 for LiCriterion.xi_sq_factorization_paired_of_genus_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:02.020218+00:00
-- url     : https://prove2.me/submissions/615077ad-085f-4762-a0c2-8edacd08cedc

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
import Theorems.hex_4d.hex_9d.Thm_LiCriterion_xiE1ShiftedProd_sq_eq_tprod_xiPairedFactor_of_genus_one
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
theorem _root_.solution
    (hgenus : Summable (fun ρ : NontrivialZero => (1 : ℝ) / ‖ρ.val‖ ^ 2))
    (hhad : ∃ a : ℂ, ∀ s : ℂ, riemannXi s = Complex.exp a * xiE1ShiftedProd s) :
    ∃ a₂ : ℂ, ∀ s : ℂ,
      (riemannXi s) ^ 2 = Complex.exp a₂ * ∏' ρ : NontrivialZero, xiPairedFactor ρ s := by
  classical
  obtain ⟨a, hξ⟩ := hhad
  refine ⟨(2 : ℂ) * a, ?_⟩
  intro s
  have hprod : (xiE1ShiftedProd s) ^ 2 = ∏' ρ : NontrivialZero, xiPairedFactor ρ s :=
    xiE1ShiftedProd_sq_eq_tprod_xiPairedFactor_of_genus_one hgenus s
  calc
    (riemannXi s) ^ 2
        = (Complex.exp a * xiE1ShiftedProd s) ^ 2 := by simp [hξ s]
    _ = (Complex.exp a) ^ 2 * (xiE1ShiftedProd s) ^ 2 := by
          simp [mul_pow]
    _ = Complex.exp ((2 : ℂ) * a) * (xiE1ShiftedProd s) ^ 2 := by
          have hexp : (Complex.exp a) ^ 2 = Complex.exp ((2 : ℂ) * a) := by
            simp [pow_two, Complex.exp_add, two_mul]
          simp [hexp]
    _ = Complex.exp ((2 : ℂ) * a) * ∏' ρ : NontrivialZero, xiPairedFactor ρ s := by
          simp [hprod]
end LiCriterion
