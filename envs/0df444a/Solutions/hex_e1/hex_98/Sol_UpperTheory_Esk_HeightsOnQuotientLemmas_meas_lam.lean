-- Prove2me | solution 1 for UpperTheory.Esk.HeightsOnQuotientLemmas.meas_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:36:33.797717+00:00
-- url     : https://prove2.me/submissions/a9fddf01-6702-4edb-8588-c3a0c97e09d5

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_67.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HeightsOnQuotientProof
import Theorems.hex_8c.hex_71.Thm_UpperTheory_Esk_HeightsOnQuotientLemmas_meas_htY

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HeightsOnQuotientLemmas
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.HeightsOnQuotientLemmas
theorem _root_.solution (hA : D.Ax) (T : ℝ) : MeasurableSet (D.abelian₂ T) := by
  have := hA.cF
  have e : D.abelian₂ T = ⋂ s : Fin 2 → F, ⋂ (_ : s ≠ 0), {y | D.HtY s y ≤ T} := by
    ext y
    simp only [Dat.abelian₂, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ => measurableSet_le (meas_htY D hA s) measurable_const
end UpperTheory.Esk.HeightsOnQuotientLemmas
