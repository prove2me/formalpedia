-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.tm_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:10:28.384396+00:00
-- url     : https://prove2.me/submissions/ec6e92fa-fff9-4917-a8c7-9b3b358afb35

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_42.hex_ef.Thm_UpperTheory_Esk_KernelLevelTransform_tm_center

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
theorem _root_.solution (hB : B1b) (k : I → ℕ) (hc : D.Compat k) (ω : D.Om) (w : X I) (p : X I × Gf) (g g' : GL (Fin 2) F)
    (h : (g : PG F) = g') : tm D k ω w p g = tm D k ω w p g' := by
  have h2 := QuotientGroup.eq.1 h
  have : g' = g * (g⁻¹ * g') := by group
  rw [this, tm_center D hB k hc ω w p g _ h2]
end UpperTheory.Esk.KernelLevelTransform
