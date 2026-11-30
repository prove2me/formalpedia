-- Prove2me | Theorems.hex_1f.hex_7d.Thm_GlobalTheory_CartanExists_sign_ne_zero
-- name    : GlobalTheory.CartanExists.sign_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:16:37.488525+00:00
-- url     : https://prove2.me/theorems/1f7d2382-d869-5ef0-b6f2-59edf016d43a
-- title:
--   Cartan Exists: sign ne zero
-- statement:
--   The Cartan Exists construction uses the sign ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCartanDecomposition.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCartanDecomposition.lean#L19-L20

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

theorem GlobalTheory.CartanExists.sign_ne_zero (i : Fin n) : (if ε i then (1 : ℂ) else -1) ≠ 0 := by sorry
