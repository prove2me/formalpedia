-- Prove2me | Theorems.hex_08.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_irreducible_of_share
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.irreducible_of_share
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:41:40.638524+00:00
-- url     : https://prove2.me/theorems/08d4a3ba-3144-5f0b-b19a-33335b755b2f
-- title:
--   Conc N: irreducible of share
-- statement:
--   The Conc N construction uses the irreducible of share property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L22-L33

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

theorem Formalism.L2.GlobalTheoryTheory.ConcN.irreducible_of_share : IrreducibleOfShare := by sorry
