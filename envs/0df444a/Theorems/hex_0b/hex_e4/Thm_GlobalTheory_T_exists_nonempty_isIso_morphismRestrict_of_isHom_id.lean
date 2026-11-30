-- Prove2me | Theorems.hex_0b.hex_e4.Thm_GlobalTheory_T_exists_nonempty_isIso_morphismRestrict_of_isHom_id
-- name    : GlobalTheory.T.exists_nonempty_isIso_morphismRestrict_of_isHom_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:07:03.787516+00:00
-- url     : https://prove2.me/theorems/0be4cbed-6d14-5587-9e09-c56a92d19c8f
-- title:
--   T: exists nonempty is Iso morphism Restrict of is Hom id
-- statement:
--   The T construction uses the exists nonempty is Iso morphism Restrict of is Hom id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsoMorphismRestrictOfIsHomIdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsIsoMorphismRestrictOfIsHomIdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_33.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsoMorphismRestrictOfIsHomId
import Mathlib
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoMorphismRestrictOfLocalDominantSections
import Definitions.hex_ed.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsIsoMorphismRestrictOfIsHomIdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.ZH
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_nonempty_isIso_morphismRestrict_of_isHom_id : ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] (Y M : RatModel o Ω) (q : Y.Z ⟶ M.Z), M.IsHom Y (AlgHom.id o Ω) q → ∃ U : M.Z.Opens, (U : Set M.Z).Nonempty ∧ IsIso (q ∣_ U) := by sorry
