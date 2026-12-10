-- Prove2me | Theorems.hex_0e.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_link_irreducible_all_rows
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.link_irreducible_all_rows
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:03:41.570436+00:00
-- url     : https://prove2.me/theorems/0e490a8d-e5ed-5513-a44a-34b15e0078d2
-- title:
--   Conc N: link irreducible all rows
-- statement:
--   The Conc N construction uses the link irreducible all rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L631-L645
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L631-L645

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders

theorem Formalism.L2.GlobalTheoryTheory.ConcN.link_irreducible_all_rows : FamilyIrreducibleOfCountWeightSizes := by sorry
