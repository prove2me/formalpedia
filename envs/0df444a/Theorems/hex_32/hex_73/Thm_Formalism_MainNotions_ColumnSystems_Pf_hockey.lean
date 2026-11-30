-- Prove2me | Theorems.hex_32.hex_73.Thm_Formalism_MainNotions_ColumnSystems_Pf_hockey
-- name    : Formalism.MainNotions.ColumnSystems.Pf.hockey
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:13.202106+00:00
-- url     : https://prove2.me/theorems/32736c55-3839-5c26-b90a-d7442424e249
-- title:
--   Pf: hockey
-- statement:
--   The Pf construction uses the hockey property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountUp.lean#L69-L75

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.hockey (r B : ℕ) : ∑ i ∈ Finset.range (B + 1), Nat.choose (i + r) r = Nat.choose (B + r + 1) (r + 1) := by sorry
