-- Prove2me | Theorems.hex_19.hex_67.Thm_GlobalTheory_EtaleCompletionLift_isNilpotent_ker
-- name    : GlobalTheory.EtaleCompletionLift.isNilpotent_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:41:32.739164+00:00
-- url     : https://prove2.me/theorems/19673b44-fb6d-59bb-9b20-7b23a5cda8c1
-- title:
--   Etale Completion Lift: is Nilpotent ker
-- statement:
--   The Etale Completion Lift construction uses the is Nilpotent ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L143-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L143-L152

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift

theorem GlobalTheory.EtaleCompletionLift.isNilpotent_ker {E C : Type} [CommRing E] [CommRing C] {I : Ideal E} {v : E →+* C} (hv : RingHom.ker v = I)
    (n : ℕ) (w : E ⧸ I ^ (n + 1) →+* C) (hw : ∀ x, w (Ideal.Quotient.mk _ x) = v x) :
    IsNilpotent (RingHom.ker w) := by sorry
