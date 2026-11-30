-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryPartBound.vecMul_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:17:27.920656+00:00
-- url     : https://prove2.me/submissions/145c9639-f0e5-4304-8941-e7a68300c9e1

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_f6.hex_60.Thm_UpperTheory_Esk_ImaginaryPartBound_e_ne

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryPartBound
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.ImaginaryPartBound
theorem _root_.solution (δ : GL (Fin 2) F) : (![0, 1] : Fin 2 → F) ᵥ* δ.val ≠ 0 := by
  intro h
  apply e_ne (F := F)
  have := congrArg (fun x => x ᵥ* (δ⁻¹ : GL (Fin 2) F).val) h
  simp [Matrix.vecMul_vecMul] at this
end UpperTheory.Esk.ImaginaryPartBound
