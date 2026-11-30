-- Prove2me | Theorems.hex_25.hex_d7.Thm_GlobalTheory_CartanExists_isInK_of_mem
-- name    : GlobalTheory.CartanExists.isInK_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:16:37.915429+00:00
-- url     : https://prove2.me/theorems/25d7e8fe-5cde-5f54-afa8-68a367aee88f
-- title:
--   Cartan Exists: is In K of mem
-- statement:
--   The Cartan Exists construction uses the is In K of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCartanDecomposition.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCartanDecomposition.lean#L22-L30

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_9f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCartanDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
open GlobalTheory GlobalTheory.CartanExists
variable {n : ℕ} (ε : Fin n → Bool)

theorem GlobalTheory.CartanExists.isInK_of_mem {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ ReciprocityTheory.ChartRestriction.DS.Kset ε) : IsInK ε k := by sorry
