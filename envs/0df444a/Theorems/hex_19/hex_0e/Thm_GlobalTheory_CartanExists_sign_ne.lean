-- Prove2me | Theorems.hex_19.hex_0e.Thm_GlobalTheory_CartanExists_sign_ne
-- name    : GlobalTheory.CartanExists.sign_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:16:27.973311+00:00
-- url     : https://prove2.me/theorems/190ef3b5-33b3-516c-812a-b2634455cecc
-- title:
--   Cartan Exists: sign ne
-- statement:
--   The Cartan Exists construction uses the sign ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCartanDecomposition.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCartanDecomposition.lean#L15-L17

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

theorem GlobalTheory.CartanExists.sign_ne {i j : Fin n} (h : ε i ≠ ε j) :
    (if ε i then (1 : ℂ) else -1) ≠ (if ε j then (1 : ℂ) else -1) := by sorry
