-- Prove2me | Theorems.hex_13.hex_92.Thm_UpperTheory_Lit_Mix_comb
-- name    : UpperTheory.Lit.Mix.comb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:14.621336+00:00
-- url     : https://prove2.me/theorems/13929bde-f2c3-4f8b-bd7c-f70f0a95befe
-- title:
--   Mix: comb
-- statement:
--   The Mix construction uses the comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/Imports.lean#L3-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/GeneralLinearGroups/Imports.lean#L3-L68

import Mathlib
import Definitions.hex_dc.hex_60.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Lit.Mix.comb :
    ∀ (s : ℕ) (L : Finset (Fin s)) (g : Fin s → ℤ), (∃ a ∈ L, g a ≤ 0) → ∃ S : Finset (Fin s), S ⊆ L ∧ S.Nonempty ∧ (∀ a ∈ S, ∀ b ∈ L, b ∉ S → 2 ≤ |g a - g b|) ∧ 2 * ∑ a ∈ S, g a ≤ (S.card : ℤ) * ((S.card : ℤ) - 1) := by sorry
