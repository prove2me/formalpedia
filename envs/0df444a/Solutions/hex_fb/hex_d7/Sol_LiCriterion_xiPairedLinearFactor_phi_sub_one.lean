-- Prove2me | solution 1 for LiCriterion.xiPairedLinearFactor_phi_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:02:51.083734+00:00
-- url     : https://prove2.me/submissions/9d400c45-fe85-4f66-a609-3d17446f54ac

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
import Theorems.hex_25.hex_92.Thm_LiCriterion_xiPairedLinearFactor_sub_one

set_option autoImplicit false
open Complex Real Set Function Filter
open scoped Topology ComplexConjugate
set_option linter.style.longFile 5300
open LiCriterion
namespace LiCriterion
theorem _root_.solution {z : ℂ} (hz1 : z ≠ (1 : ℂ))
    (ρ : NontrivialZero) :
    xiPairedLinearFactor ρ (1 / (1 - z)) - 1
      =
    z / ((ρ.val * (pairedZero ρ).val) * (1 - z) ^ 2) := by
  have hzsub : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hρ0 : (ρ.val : ℂ) ≠ 0 := NontrivialZero.ne_zero ρ
  have hpair0 : ((pairedZero ρ).val : ℂ) ≠ 0 := NontrivialZero.ne_zero (pairedZero ρ)
  rw [xiPairedLinearFactor_sub_one]
  field_simp [hzsub, hρ0, hpair0]
  ring
end LiCriterion
