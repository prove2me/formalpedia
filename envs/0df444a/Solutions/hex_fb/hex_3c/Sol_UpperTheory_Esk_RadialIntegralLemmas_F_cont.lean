-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.F_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:36:11.683254+00:00
-- url     : https://prove2.me/submissions/a62e4ca4-e3f4-4b6a-ad53-feb74262094e

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.RadialIntegralLemmas
theorem _root_.solution (h1 : B1a) (h2 : B1b) (k : ℕ) (g : GL (Fin 2) ℝ) : Continuous (F k g) := by
  unfold B1a at h1
  unfold B1b at h2
  obtain ⟨-, -, -, -, -, -, hjc, hqc, -⟩ := h2
  exact ((hqc k).comp (continuous_id.prodMk (h1.2.2 g).1)).mul (hjc k g)
end UpperTheory.Esk.RadialIntegralLemmas
