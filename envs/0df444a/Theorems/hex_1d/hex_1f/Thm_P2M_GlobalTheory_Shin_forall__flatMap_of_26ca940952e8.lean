-- Prove2me | Theorems.hex_1d.hex_1f.Thm_P2M_GlobalTheory_Shin_forall__flatMap_of_26ca940952e8
-- name    : P2M_GlobalTheory_Shin_forall__flatMap_of_26ca940952e8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:32:18.374357+00:00
-- url     : https://prove2.me/theorems/1d1f8b72-4fa8-42bc-8d0b-93bb8cfea721
-- title:
--   P2 M Global Theory Shin forall  flat Map of 26ca940952e8: P2 M Global Theory Shin forall  flat Map of 26ca940952e8
-- statement:
--   The P2 M Global Theory Shin forall  flat Map of 26ca940952e8 construction uses the P2 M Global Theory Shin forall  flat Map of 26ca940952e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductShintaniLiftGalois.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraProductShintaniLiftGalois.lean#L39-L45

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterGLFiniteFieldFrobeniusPowStatement
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLFrobeniusPowStatement
import Definitions.hex_3c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductCuspidalGLListPropertiesStatement
import Definitions.hex_a3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraProductShintaniLiftGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin

theorem P2M_GlobalTheory_Shin_forall__flatMap_of_26ca940952e8 {α β : Type} (R : β → β → Prop) (L : List α) (f g : α → List β)
    (h : ∀ p ∈ L, List.Forall₂ R (f p) (g p)) : List.Forall₂ R (L.flatMap f) (L.flatMap g) := by sorry

alias «GlobalTheory».«Shin».«forall₂_flatMap_of» := P2M_GlobalTheory_Shin_forall__flatMap_of_26ca940952e8
