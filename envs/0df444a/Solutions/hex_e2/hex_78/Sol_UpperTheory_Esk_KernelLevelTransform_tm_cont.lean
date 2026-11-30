-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.tm_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:14:43.053233+00:00
-- url     : https://prove2.me/submissions/8c861fd3-447b-4c4c-aad5-75ca18917f5a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix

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
theorem _root_.solution (hB : B1b) (k : I → ℕ) (ω : D.Om) (w : X I) (x : Gf) (g : GL (Fin 2) F) :
    Continuous fun z : X I => tm D k ω w (z, x) g := by
  have h1 : Continuous fun z : X I => qq k z (D.act g w) := by
    unfold qq
    exact continuous_finsetProd _ fun v _ =>
      (hB.2.2.2.2.2.2.2.1 (k v)).comp (((continuous_apply v).prodMk continuous_const : Continuous fun z : X I => (z v, D.act g w v)))
  show Continuous fun z : X I => D.ee ((D.rep ω)⁻¹ * (D.j g)⁻¹ * x) * (qq k z (D.act g w) * D.J k g w)
  exact continuous_const.mul (h1.mul continuous_const)
end UpperTheory.Esk.KernelLevelTransform
