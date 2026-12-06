-- Prove2me | Theorems.hex_44.hex_a0.Thm_GlobalTheory_ThetaParseval_mem_ratVec_iff
-- name    : GlobalTheory.ThetaParseval.mem_ratVec_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:38:56.571258+00:00
-- url     : https://prove2.me/theorems/44a0d2ed-4523-5764-b919-223b536681dd
-- title:
--   Theta Parseval: mem rat Vec iff
-- statement:
--   The Theta Parseval construction uses the mem rat Vec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRatVecIff.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRatVecIff.lean#L13-L19

import Mathlib
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatVecIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.ThetaParseval

theorem GlobalTheory.ThetaParseval.mem_ratVec_iff {F : Type} [Field F] [NumberField F] {κ : Type} (x : κ → AdeleRing (𝓞 F) F) :
    x ∈ ratVec F κ ↔ ∃ ξ : κ → F, x = fun i => algebraMap F (AdeleRing (𝓞 F) F) (ξ i) := by sorry
