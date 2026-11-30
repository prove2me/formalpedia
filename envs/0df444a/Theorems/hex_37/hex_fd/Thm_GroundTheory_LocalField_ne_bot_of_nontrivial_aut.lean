-- Prove2me | Theorems.hex_37.hex_fd.Thm_GroundTheory_LocalField_ne_bot_of_nontrivial_aut
-- name    : GroundTheory.LocalField.ne_bot_of_nontrivial_aut
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:07:54.984601+00:00
-- url     : https://prove2.me/theorems/37fd82c3-f91c-46ae-bafd-9991248bbb25
-- title:
--   Local Field: ne bot of nontrivial aut
-- statement:
--   The Local Field construction uses the ne bot of nontrivial aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L12-L19

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation

theorem GroundTheory.LocalField.ne_bot_of_nontrivial_aut {F E : Type*} [Field F] [Field E] [Algebra F E]
    (M : IntermediateField F E) [FiniteDimensional F M] [IsGalois F M]
    (hM : Nontrivial (M ≃ₐ[F] M)) : M ≠ ⊥ := by sorry
