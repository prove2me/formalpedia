-- Prove2me | Theorems.hex_44.hex_4f.Thm_GlobalTheory_T_adjoin_inverse_is_localization_away
-- name    : GlobalTheory.T.adjoin_inverse_is_localization_away
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:47.646088+00:00
-- url     : https://prove2.me/theorems/444f5e0b-da06-540c-b218-ada0d212c943
-- title:
--   T: adjoin inverse is localization away
-- statement:
--   The T construction uses the adjoin inverse is localization away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdjoinInverseIsLocalizationAwayStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdjoinInverseIsLocalizationAwayStatement.lean#L5-L8

import Mathlib
import Definitions.hex_00.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseIsLocalizationAway
import Mathlib
import Definitions.hex_70.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseIsLocalizationAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adjoin_inverse_is_localization_away : ∀ (Ω : Type) [Field Ω] [CharZero Ω] (A S' : Subalgebra ℚ Ω) (G : Set Ω), A = Algebra.adjoin ℚ G →
    ∀ (g : A), g ≠ 0 → S' = Algebra.adjoin ℚ (insert (g : Ω)⁻¹ G) → ∀ (hle : A ≤ S'),
    @IsLocalization.Away A _ g S' _ (Subalgebra.inclusion hle).toRingHom.toAlgebra := by sorry
