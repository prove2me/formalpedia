-- Prove2me | Theorems.hex_00.hex_c0.Thm_GlobalTheory_GramCount_exists_isPrimitive_invol_invariant
-- name    : GlobalTheory.GramCount.exists_isPrimitive_invol_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T07:28:29.080808+00:00
-- url     : https://prove2.me/theorems/00c05819-f348-5c08-9cb8-5b8969e2aa89
-- title:
--   Gram Count: exists is Primitive invol invariant
-- statement:
--   The Gram Count construction uses the exists is Primitive invol invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimitiveAddCharInvolutionInvariant.lean#L8-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsPrimitiveAddCharInvolutionInvariant.lean#L8-L43

import Mathlib
import Definitions.hex_00.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimOfIsUnitDet
import Definitions.hex_e5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveAddCharInvolutionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GramCount
open scoped Classical
open GlobalTheory GlobalTheory.GramCount

theorem GlobalTheory.GramCount.exists_isPrimitive_invol_invariant {B : Type} [CommRing B] [Fintype B] (c : B →+* B)
    (hc : ∀ u, c (c u) = u) (ω : B) (hω : IsUnit (ω - c ω))
    (hfix : ∀ t, c t = t → t ≠ 0 → IsUnit t) :
    ∃ χ : AddChar B ℂ, χ.IsPrimitive ∧ ∀ u, χ (c u) = χ u := by sorry
