-- Prove2me | Theorems.hex_40.hex_5b.Thm_Formalism_MainNotions_G_ColumnFamilies_iv_inj
-- name    : Formalism.MainNotions.G.ColumnFamilies.iv_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:06:31.276183+00:00
-- url     : https://prove2.me/theorems/405bba76-a1d7-4a07-9ea7-11d41236518a
-- title:
--   Column Families: iv inj
-- statement:
--   The Column Families construction uses the iv inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/PeBnOfLt.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/PeBnOfLt.lean#L11-L14

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_9f.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_PeBnOfLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.ColumnFamilies.iv_inj (N n : ℕ) : Function.Injective (iv N n) := by sorry
