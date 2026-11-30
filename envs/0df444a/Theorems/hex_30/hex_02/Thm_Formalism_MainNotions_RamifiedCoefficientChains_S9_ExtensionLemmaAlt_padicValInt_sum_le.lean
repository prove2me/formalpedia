-- Prove2me | Theorems.hex_30.hex_02.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_padicValInt_sum_le
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.padicValInt_sum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:39:04.70183+00:00
-- url     : https://prove2.me/theorems/3002c734-8cef-40d7-8459-43ad2ec0250e
-- title:
--   Extension Lemma Alt: padic Val Int sum le
-- statement:
--   The Extension Lemma Alt construction uses the padic Val Int sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PadicValNatFactorialSucc.lean#L66-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PadicValNatFactorialSucc.lean#L66-L122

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.padicValInt_sum_le (p : ℕ) [Fact p.Prime] (bb S η a : ℕ) (hab : a + η < bb) (X : Finset ℤ)
    (hX : ∀ x ∈ X, x ≠ 0 ∧ ((1 - ((bb + S : ℕ) : ℤ) ≤ x ∧ x ≤ (a : ℤ) - bb) ∨
      (1 - (η : ℤ) ≤ x ∧ x ≤ ((η + a : ℕ) : ℤ)))) :
    (p - 1) * ∑ x ∈ X, padicValInt p x ≤
      2 * a + 2 * η + S + (p - 1) * (Nat.log p (bb - a - 1) + 1) := by sorry
