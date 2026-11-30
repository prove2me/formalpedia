-- Prove2me | solution 1 for LiCriterion.summable_weighted_Li_paired_summand_of_weighted_genus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:02:53.193543+00:00
-- url     : https://prove2.me/submissions/c932a177-e35a-43a4-8e72-9fb3727670f3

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
import Theorems.hex_98.hex_f6.Thm_LiCriterion_summable_inv_norm_sq_zeros_with_multiplicity_of_weighted_genus
import Theorems.hex_6d.hex_6b.Thm_LiCriterion_summable_Li_paired_summand_withMultiplicity_of_genus_one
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
    (hgenus : Summable
      (fun ρ : NontrivialZero => (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2))
    (n : ℕ) :
    Summable
      (fun ρ : NontrivialZero =>
        (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ) := by
  classical
  have hsigma_genus := summable_inv_norm_sq_zeros_with_multiplicity_of_weighted_genus hgenus
  have hsigma :
      Summable (fun i : XiZeroWithMultiplicity => liPairedSummand n i.1) :=
    summable_Li_paired_summand_withMultiplicity_of_genus_one hsigma_genus n
  have hweighted :
      HasSum
        (fun ρ : NontrivialZero =>
          ∑' k : Fin (analyticOrderNatAt riemannXi ρ.val), liPairedSummand n ρ)
        (∑' i : XiZeroWithMultiplicity, liPairedSummand n i.1) := by
    simpa [XiZeroWithMultiplicity] using
      hsigma.hasSum.sigma
        (fun ρ =>
          hasSum_fintype (fun _ : Fin (analyticOrderNatAt riemannXi ρ.val) =>
            liPairedSummand n ρ))
  refine hweighted.summable.congr ?_
  intro ρ
  calc
    (∑' k : Fin (analyticOrderNatAt riemannXi ρ.val), liPairedSummand n ρ)
        = ∑ k : Fin (analyticOrderNatAt riemannXi ρ.val), liPairedSummand n ρ := by
            simp
    _ = (analyticOrderNatAt riemannXi ρ.val : ℂ) * liPairedSummand n ρ := by
          simp [Finset.card_univ, nsmul_eq_mul]
end LiCriterion
