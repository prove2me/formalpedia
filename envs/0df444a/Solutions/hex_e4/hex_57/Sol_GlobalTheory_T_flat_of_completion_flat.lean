-- Prove2me | solution 1 for GlobalTheory.T.flat_of_completion_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:38:15.272498+00:00
-- url     : https://prove2.me/submissions/345c78f5-de1a-4dbb-8f4a-5e849fbf7473

import Mathlib
import Definitions.hex_64.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatOfCompletionFlat
import Mathlib
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatOfCompletionFlatStatement
import Theorems.hex_f7.hex_a1.Thm_GlobalTheory_CompletionFlat_flat_of_finite_of_flat_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A R : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing R] (ψ : AdicCompletion (maximalIdeal A) A →+* R), ψ.Finite → (ψ.comp (algebraMap A (AdicCompletion (maximalIdeal A) A))).Flat → ψ.Flat := by
  first | exact @GlobalTheory.CompletionFlat.flat_of_finite_of_flat_comp | exact GlobalTheory.CompletionFlat.flat_of_finite_of_flat_comp | (intros; apply GlobalTheory.CompletionFlat.flat_of_finite_of_flat_comp <;> assumption)
end _root_.GlobalTheory.T
