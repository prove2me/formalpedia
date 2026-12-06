-- Prove2me | solution 2 for GlobalTheory.T.valuation_algHom_eq_of_inertPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:35.916122+00:00
-- url     : https://prove2.me/submissions/0b430a2d-22f4-4dc4-9cce-b64e2dbb97b4

import Mathlib
import Definitions.hex_f4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrime
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_02.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgHomEqOfInertPrimeStatement
import Theorems.hex_0e.hex_a8.Thm_GlobalTheory_InertConjVal_val_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E)), Formalism.UG.IsInertAt F E v w → ∀ x : E, w.valuation E (σ x) = w.valuation E x := by
  first | exact @GlobalTheory.InertConjVal.val_conj | exact GlobalTheory.InertConjVal.val_conj | (intros; apply GlobalTheory.InertConjVal.val_conj <;> assumption)
end _root_.GlobalTheory.T
