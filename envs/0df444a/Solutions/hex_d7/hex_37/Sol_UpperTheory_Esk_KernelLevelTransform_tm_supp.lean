-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.tm_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:27:02.068939+00:00
-- url     : https://prove2.me/submissions/9d76fe2d-5240-42f2-b9e0-f4333591e5df

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_a5.hex_56.Thm_UpperTheory_Esk_KernelLevelTransform_smulO_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (k : I → ℕ) (ω : D.Om) (w : X I) (γ : PG F) (z : X I) (x : Gf)
    (h : ¬ γ • ω = ((x : Gf) : Gf ⧸ D.H)) : tm D k ω w (z, x) γ.out = 0 := by
  unfold tm
  rw [Dat.ee, dif_neg, zero_mul]
  intro hm
  apply h
  rw [smulO_out]
  apply QuotientGroup.eq.2
  simpa [_root_.mul_inv_rev, mul_assoc] using hm
end UpperTheory.Esk.KernelLevelTransform
