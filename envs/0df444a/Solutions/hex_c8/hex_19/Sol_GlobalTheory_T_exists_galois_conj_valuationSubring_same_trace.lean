-- Prove2me | solution 1 for GlobalTheory.T.exists_galois_conj_valuationSubring_same_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:22.331771+00:00
-- url     : https://prove2.me/submissions/04cb1d0a-cf46-4434-a66c-1db2eae8797b

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisConjValuationSubringSameTrace
import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisConjValuationSubringSameTraceStatement
import Theorems.hex_1c.hex_ac.Thm_GlobalTheory_KZ_ES_exists_conj_of_same_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L] (W₁ W₂ : ValuationSubring L), (∀ a : F, algebraMap F L a ∈ W₁ ↔ algebraMap F L a ∈ W₂) → ∃ σ : L ≃ₐ[F] L, ∀ x : L, σ x ∈ W₂ ↔ x ∈ W₁ := by
  first | exact @GlobalTheory.KZ.ES.exists_conj_of_same_trace | exact GlobalTheory.KZ.ES.exists_conj_of_same_trace | (intros; apply GlobalTheory.KZ.ES.exists_conj_of_same_trace <;> assumption)
end _root_.GlobalTheory.T
