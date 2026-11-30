-- Prove2me | Theorems.hex_03.hex_b8.Thm_GlobalTheory_CompanionTheory_Jp_Twist_twist_gam
-- name    : GlobalTheory.CompanionTheory.Jp.Twist.twist_gam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:51:27.053731+00:00
-- url     : https://prove2.me/theorems/03b833b5-ff77-5aba-a15d-87bfa55e6cb5
-- title:
--   Twist: twist gam
-- statement:
--   The Twist construction uses the twist gam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSquareCongruenceConjugation.lean#L18-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LevelSquareCongruenceConjugation.lean#L18-L85

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_ea.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelSquareCongruenceConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Twist

theorem GlobalTheory.CompanionTheory.Jp.Twist.twist_gam : ∀ (O L : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (n : ℕ) (ϖ : O), Irreducible ϖ → ∀ w : Lˣ, (w : L) = algebraMap O L ϖ → ∀ γ ∈ Gam2 (n := n) ϖ,
      ∃ j' : GL (Ix n) O, inL γ * tauM w = tauM w * inL j' ∧ resK j' = 1 := by sorry
