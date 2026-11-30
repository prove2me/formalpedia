-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.radial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:14:24.448288+00:00
-- url     : https://prove2.me/submissions/0d3ca623-f825-4bb1-bdb7-b9db8637c555

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_31.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExtendMatrixByIdentityAlongIndicesMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Real
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ReproducingFormulaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ReproducingFormulaLemmas
theorem _root_.solution (m : ℕ) :
    ∫ r in Set.Ioo (0 : ℝ) 1, ((m : ℝ) + 1) / π * r * (1 - r ^ 2) ^ m = 1 / (2 * π) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => -(1 - r ^ 2) ^ (m + 1) / (2 * π))
      (((m : ℝ) + 1) / π * x * (1 - x ^ 2) ^ m) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub 1
    refine ((h1.pow (m + 1)).neg.div_const (2 * π)).congr_deriv ?_
    have hπ : π ≠ 0 := pi_ne_zero
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have hi : IntervalIntegrable (fun x : ℝ => ((m : ℝ) + 1) / π * x * (1 - x ^ 2) ^ m) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => ((m : ℝ) + 1) / π * x * (1 - x ^ 2) ^ m)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp
  ring
end UpperTheory.Esk.ReproducingFormulaLemmas
