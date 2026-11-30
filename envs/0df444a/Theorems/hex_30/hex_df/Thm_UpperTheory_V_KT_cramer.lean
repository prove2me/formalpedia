-- Prove2me | Theorems.hex_30.hex_df.Thm_UpperTheory_V_KT_cramer
-- name    : UpperTheory.V.KT.cramer
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:20:02.300604+00:00
-- url     : https://prove2.me/theorems/30dfb61f-d317-4a29-adaa-24ae0bc6a530
-- title:
--   KT: cramer
-- statement:
--   The KT construction uses the cramer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Cramer.lean#L35-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/Cramer.lean#L35-L68

import Mathlib
import Definitions.hex_b7.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Cramer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder

theorem UpperTheory.V.KT.cramer :
    ∀ (N : ℕ) (G : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ), G.PosSemidef → (∀ a, (G a a).re ≤ 1) →
    (star c ⬝ᵥ (G *ᵥ c)).re ≤ 1 → ∀ a, ‖G.det‖ * ‖c a‖ ≤ (N : ℝ) ^ N := by sorry
