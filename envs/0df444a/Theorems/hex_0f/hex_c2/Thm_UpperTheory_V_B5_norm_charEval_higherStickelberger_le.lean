-- Prove2me | Theorems.hex_0f.hex_c2.Thm_UpperTheory_V_B5_norm_charEval_higherStickelberger_le
-- name    : UpperTheory.V.B5.norm_charEval_higherStickelberger_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:28.443006+00:00
-- url     : https://prove2.me/theorems/0fc2897f-fc68-50ef-967a-3be63fda10e1
-- title:
--   B5: norm char Eval higher Stickelberger le
-- statement:
--   The B5 construction uses the norm char Eval higher Stickelberger le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/NormCharEvalHigherStickelbergerLe.lean#L7-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/NormCharEvalHigherStickelbergerLe.lean#L7-L50

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_62.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_GroupRingCharEvalStickelbergerYNeZeroOfParity
import Definitions.hex_cc.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BUpper
import Definitions.hex_16.hex_18.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_NormCharEvalHigherStickelbergerLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5

theorem UpperTheory.V.B5.norm_charEval_higherStickelberger_le :
    ∀ {N : ℕ} [NeZero N] {Γ : Type} [CommGroup Γ] (π : (ZMod N)ˣ →* Γ) (χ : Γ →* ℂˣ) (a : ℕ) (ha : a.Coprime N) (k : ℕ), 2 ≤ N → 1 ≤ k → ‖ev ℚ χ (yEl k a ha π)‖ ≤ (sizeY N a k : ℝ) := by sorry
