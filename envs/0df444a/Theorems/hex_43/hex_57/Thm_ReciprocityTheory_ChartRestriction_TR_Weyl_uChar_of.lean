-- Prove2me | Theorems.hex_43.hex_57.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_uChar_of
-- name    : ReciprocityTheory.ChartRestriction.TR.Weyl.uChar_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:27:56.000209+00:00
-- url     : https://prove2.me/theorems/43575551-2112-58c4-aa7a-c91c0282cad7
-- title:
--   Weyl: u Char of
-- statement:
--   The Weyl construction uses the u Char of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/UCharOf.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/SymplecticTraces/WeylCharacters/UCharOf.lean#L13-L36

import Definitions.hex_81.hex_66.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Statement
import Definitions.hex_70.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_BranchModel
import Definitions.hex_d0.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousTorepK
import Definitions.hex_1e.hex_f9.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_UCharOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS.S7

theorem ReciprocityTheory.ChartRestriction.TR.Weyl.uChar_of (hS : SqCharStatement) : UCharStatement := by sorry
