-- Prove2me | Theorems.hex_07.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_numbers_dominant_large
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.numbers_dominant_large
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T17:42:40.693557+00:00
-- url     : https://prove2.me/theorems/07433902-c7c6-5929-888a-e8126742b019
-- title:
--   Conc N: numbers dominant large
-- statement:
--   The Conc N construction uses the numbers dominant large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L40-L53

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol

theorem Formalism.L2.GlobalTheoryTheory.ConcN.numbers_dominant_large : NumbersDominantLarge := by sorry
