-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.tm_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:44.849585+00:00
-- url     : https://prove2.me/submissions/01681678-4f2f-4b37-8fe2-26dcab8842d2

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_2a.hex_5a.Thm_UpperTheory_Esk_KernelLevelTransform_ee_mul_right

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
theorem _root_.solution (k : I → ℕ) (ω : D.Om) (w : X I) (g : GL (Fin 2) F) (z : X I) (x : Gf) (h : D.H) :
    tm D k ω w (z, x * h) g = D.χ h * tm D k ω w (z, x) g := by
  unfold tm
  rw [show (D.rep ω)⁻¹ * (D.j g)⁻¹ * (x * h) = (D.rep ω)⁻¹ * (D.j g)⁻¹ * x * h by group, ee_mul_right]
  ring
end UpperTheory.Esk.KernelLevelTransform
