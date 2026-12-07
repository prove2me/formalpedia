-- Prove2me | Theorems.hex_05.hex_9c.Thm_GlobalTheory_LocTypeExt_imgSpan_le
-- name    : GlobalTheory.LocTypeExt.imgSpan_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:09:17.743942+00:00
-- url     : https://prove2.me/theorems/059cc36d-69ac-5586-b91d-2b1f80ba2b77
-- title:
--   Loc Type Ext: img Span le
-- statement:
--   The Loc Type Ext construction uses the img Span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationRestrictionIntertwinerExists.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationRestrictionIntertwinerExists.lean#L34-L39

import Mathlib
import Definitions.hex_74.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLocType
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_1a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionSubmoduleFunctionalInjectiveStatement
import Definitions.hex_98.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationRestrictionIntertwinerExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL GlobalTheory.LocTypeGood
open GlobalTheory GlobalTheory.LocTypeExt

theorem GlobalTheory.LocTypeExt.imgSpan_le {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ G V) (ρ : Representation ℂ G W) (S : Submodule ℂ W)
    (h : ∀ T : V →ₗ[ℂ] W, (∀ g v, T (π g v) = ρ g (T v)) → ∀ v, T v ∈ S) : imgSpan π ρ ≤ S := by sorry
