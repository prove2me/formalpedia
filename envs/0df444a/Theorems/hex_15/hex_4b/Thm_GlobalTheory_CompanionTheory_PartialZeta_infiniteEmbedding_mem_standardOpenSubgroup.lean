-- Prove2me | Theorems.hex_15.hex_4b.Thm_GlobalTheory_CompanionTheory_PartialZeta_infiniteEmbedding_mem_standardOpenSubgroup
-- name    : GlobalTheory.CompanionTheory.PartialZeta.infiniteEmbedding_mem_standardOpenSubgroup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:00.923468+00:00
-- url     : https://prove2.me/theorems/154b3f5a-04ae-5002-bea7-b255e6b2a051
-- title:
--   Partial Zeta: infinite Embedding mem standard Open Subgroup
-- statement:
--   The Partial Zeta construction uses the infinite Embedding mem standard Open Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteEmbeddingMemStandardOpenSubgroup.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteEmbeddingMemStandardOpenSubgroup.lean#L11-L22

import Mathlib
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_e4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteEmbeddingMemStandardOpenSubgroup
import Theorems.hex_bf.hex_c0.Thm_GroundTheory_Global_IdeleGroup_infiniteEmbedding_mem_standardOpenSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PartialZeta

theorem GlobalTheory.CompanionTheory.PartialZeta.infiniteEmbedding_mem_standardOpenSubgroup {F : Type*} [Field F] [NumberField F]
    (w : InfinitePlace F) (a : (w.Completion)ˣ) :
    infiniteEmbedding w a ∈ standardOpenSubgroup F := by sorry
