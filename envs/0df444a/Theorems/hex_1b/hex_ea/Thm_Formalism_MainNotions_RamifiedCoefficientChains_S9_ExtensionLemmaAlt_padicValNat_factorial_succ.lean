-- Prove2me | Theorems.hex_1b.hex_ea.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_padicValNat_factorial_succ
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.padicValNat_factorial_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:44:46.579064+00:00
-- url     : https://prove2.me/theorems/1beabbf3-3c28-433f-80bb-5678ac4c1e02
-- title:
--   Extension Lemma Alt: padic Val Nat factorial succ
-- statement:
--   The Extension Lemma Alt construction uses the padic Val Nat factorial succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PadicValNatFactorialSucc.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PadicValNatFactorialSucc.lean#L5-L8

import Mathlib
import Definitions.hex_b5.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_PadicValNatFactorialSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.padicValNat_factorial_succ (p : ℕ) [Fact p.Prime] (M : ℕ) :
    padicValNat p (M + 1).factorial = padicValNat p M.factorial + padicValNat p (M + 1) := by sorry
