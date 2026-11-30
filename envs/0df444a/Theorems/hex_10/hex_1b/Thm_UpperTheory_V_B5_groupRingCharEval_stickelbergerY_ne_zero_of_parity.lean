-- Prove2me | Theorems.hex_10.hex_1b.Thm_UpperTheory_V_B5_groupRingCharEval_stickelbergerY_ne_zero_of_parity
-- name    : UpperTheory.V.B5.groupRingCharEval_stickelbergerY_ne_zero_of_parity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:33:33.73155+00:00
-- url     : https://prove2.me/theorems/101b7865-d978-4800-ac4d-73dd929fabbc
-- title:
--   B5: group Ring Char Eval stickelberger Y ne zero of parity
-- statement:
--   The B5 construction uses the group Ring Char Eval stickelberger Y ne zero of parity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/GroupRingCharEvalStickelbergerYNeZeroOfParity.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/GroupRingCharEvalStickelbergerYNeZeroOfParity.lean#L14-L29

import Definitions.hex_c1.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Chitheta
import Definitions.hex_b0.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BNzC
import Definitions.hex_fa.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BLprim
import Definitions.hex_f2.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Primlevel
import Definitions.hex_62.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_GroupRingCharEvalStickelbergerYNeZeroOfParity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5

theorem UpperTheory.V.B5.groupRingCharEval_stickelbergerY_ne_zero_of_parity :
    ∀ {N : ℕ} [NeZero N] {Γ : Type} [CommGroup Γ] (π : (ZMod N)ˣ →* Γ) (χ : Γ →* ℂˣ) (a : ℕ) (ha : a.Coprime N) (k : ℕ), 2 ≤ N → 2 ≤ a → 2 ≤ k → ((χ (π (-1)) : ℂˣ) : ℂ) = (-1) ^ k → ev ℚ χ (yEl k a ha π) ≠ 0 := by sorry
