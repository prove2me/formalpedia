-- Prove2me | Theorems.hex_3b.hex_e5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_padicValNat_sum_Ioc_add_factorial
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.padicValNat_sum_Ioc_add_factorial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:44:42.758633+00:00
-- url     : https://prove2.me/theorems/3be592d9-4ae6-4424-97ce-665f671fd3d4
-- title:
--   Extension Lemma Alt: padic Val Nat sum Ioc add factorial
-- statement:
--   The Extension Lemma Alt construction uses the padic Val Nat sum Ioc add factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PadicValNatFactorialSucc.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PadicValNatFactorialSucc.lean#L10-L16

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

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.padicValNat_sum_Ioc_add_factorial (p : ℕ) [Fact p.Prime] (K M : ℕ) (h : K ≤ M) :
    ∑ k ∈ Finset.Ioc K M, padicValNat p k + padicValNat p K.factorial = padicValNat p M.factorial := by sorry
