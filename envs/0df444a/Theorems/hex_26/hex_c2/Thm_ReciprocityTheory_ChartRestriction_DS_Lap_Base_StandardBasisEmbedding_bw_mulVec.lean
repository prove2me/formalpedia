-- Prove2me | Theorems.hex_26.hex_c2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_bw_mulVec
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding.bw_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:32:17.445154+00:00
-- url     : https://prove2.me/theorems/26c2e7fd-1aa3-52ff-b604-193feb207874
-- title:
--   Standard Basis Embedding: bw mul Vec
-- statement:
--   The Standard Basis Embedding construction uses the bw mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnitaryHaarColumns.lean#L216-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnitaryHaarColumns.lean#L216-L221

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding.bw_mulVec {c : Fin (2 * r + k + 1)} (hc : ¬ bl k r c) (h : Matrix (Fin k) (Fin k) ℂ) :
    Formalism.MainNotions.S.blockW k r h *ᵥ bvec c = bvec c := by sorry
