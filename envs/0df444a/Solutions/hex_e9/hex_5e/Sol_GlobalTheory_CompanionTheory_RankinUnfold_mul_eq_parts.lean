-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinUnfold.mul_eq_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:29.559813+00:00
-- url     : https://prove2.me/submissions/d9cebd62-98ee-4879-9753-0da20a7a7715

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
import Theorems.hex_cf.hex_c3.Thm_GlobalTheory_CompanionTheory_RankinUnfold_sum_pp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinUnfold
theorem _root_.solution (z w : ℂ) (t : ℝ) :
    z * w * (t : ℂ) = ∑ k, ∑ j, uu k * uu j * ((pp k z * pp j w * t : ℝ) : ℂ) := by
  conv_lhs => rw [← sum_pp z, ← sum_pp w]
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring
end GlobalTheory.CompanionTheory.RankinUnfold
