-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.J_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:30:57.388668+00:00
-- url     : https://prove2.me/submissions/e98bc172-38e6-43ab-80e9-a9e656b6545f

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_27.hex_47.Thm_UpperTheory_Esk_KernelLevelTransform_automorphy_factor_scalar_matrix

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
theorem _root_.solution (k : I → ℕ) (hc : D.Compat k) (c : GL (Fin 2) F) (hcc : c ∈ Subgroup.center (GL (Fin 2) F)) (w : X I) :
    D.J k c w = D.χ ⟨D.j c, D.cenH c hcc⟩ := by
  rw [hc c hcc]
  obtain ⟨h1, h2, h3⟩ := center_entries hcc
  unfold Dat.J
  refine Finset.prod_congr rfl fun v _ => ?_
  exact automorphy_factor_scalar_matrix (k v) (D.r v c) (by change D.σ v (c 1 0) = 0; rw [h2, map_zero])
    (by change D.σ v (c 0 1) = 0; rw [h1, map_zero]) (by change D.σ v (c 0 0) = D.σ v (c 1 1); rw [h3]) (w v)
end UpperTheory.Esk.KernelLevelTransform
