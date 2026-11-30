-- Prove2me | Theorems.hex_45.hex_4d.Thm_GlobalTheory_CompanionTheory_Jp_twist_low
-- name    : GlobalTheory.CompanionTheory.Jp.twist_low
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:51:27.717355+00:00
-- url     : https://prove2.me/theorems/454d15a2-6107-52ca-92f7-ad9a5ed375bc
-- title:
--   Jp: twist low
-- statement:
--   The Jp construction uses the twist low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueUpperUnipotentLift.lean#L14-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueUpperUnipotentLift.lean#L14-L59

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_69.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueUpperUnipotentLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp

theorem GlobalTheory.CompanionTheory.Jp.twist_low : ∀ (O L : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (n : ℕ) (ϖ : O), Irreducible ϖ → ∀ w : Lˣ, (w : L) = algebraMap O L ϖ →
    ∀ x : GL (Ix n) (IsLocalRing.ResidueField O), x.1.toBlocks₁₂ = 0 →
      ∃ j j' : GL (Ix n) O, inL j * tauM w = tauM w * inL j' ∧ resK j' = x := by sorry
