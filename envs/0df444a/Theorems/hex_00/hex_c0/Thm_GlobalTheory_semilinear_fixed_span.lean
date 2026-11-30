-- Prove2me | Theorems.hex_00.hex_c0.Thm_GlobalTheory_semilinear_fixed_span
-- name    : GlobalTheory.semilinear_fixed_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:45:24.072939+00:00
-- url     : https://prove2.me/theorems/00c0bd41-7cc7-54e6-be5f-ecb5c40543ce
-- title:
--   Global Theory: semilinear fixed span
-- statement:
--   The Global Theory construction uses the semilinear fixed span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearFixedSpan.lean#L5-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemilinearFixedSpan.lean#L5-L68

import Mathlib
import Definitions.hex_08.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearFixedSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.semilinear_fixed_span (L : Type) [Field L] (s : L ≃+* L) (r : ℕ) (hr : 0 < r)
    (hsr : ∀ x, (⇑s)^[r] x = x) (hsi : ∀ i, 0 < i → i < r → ∃ x, (⇑s)^[i] x ≠ x)
    (V : Type) [AddCommGroup V] [Module L V] [FiniteDimensional L V] (F : V →+ V)
    (hF : ∀ (a : L) (v : V), F (a • v) = s a • F v) (hFr : ∀ v, (⇑F)^[r] v = v) :
    Submodule.span L {v | F v = v} = ⊤ := by sorry
