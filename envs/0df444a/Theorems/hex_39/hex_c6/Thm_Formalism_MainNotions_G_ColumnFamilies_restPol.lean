-- Prove2me | Theorems.hex_39.hex_c6.Thm_Formalism_MainNotions_G_ColumnFamilies_restPol
-- name    : Formalism.MainNotions.G.ColumnFamilies.restPol
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:03:08.26205+00:00
-- url     : https://prove2.me/theorems/39c62fc4-cae3-5d88-ad72-a846003a5e9c
-- title:
--   Column Families: rest Pol
-- statement:
--   The Column Families construction uses the rest Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/PeBnOfLt.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/PeBnOfLt.lean#L59-L66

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

theorem Formalism.MainNotions.G.ColumnFamilies.restPol : RestPol := by sorry
