-- Prove2me | solution 1 for UpperTheory.Esk.ReproducingFormulaLemmas.memb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:14:13.961957+00:00
-- url     : https://prove2.me/submissions/9a1b584a-fe0f-4a2e-a6c8-e98d4d7a9f31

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
theorem _root_.solution (B1a' : B1a) (g : GL (Fin 2) ℝ) : MeasurableEmbedding (fun z : P => g • z) := by
  let h : P ≃ₜ P :=
    { toEquiv := MulAction.toPerm g, continuous_toFun := (B1a'.2.2 g).1,
      continuous_invFun := (B1a'.2.2 g⁻¹).1 }
  exact h.measurableEmbedding
end UpperTheory.Esk.ReproducingFormulaLemmas
