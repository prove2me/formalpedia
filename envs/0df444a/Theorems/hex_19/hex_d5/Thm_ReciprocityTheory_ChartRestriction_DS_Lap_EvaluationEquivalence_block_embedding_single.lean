-- Prove2me | Theorems.hex_19.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_block_embedding_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.block_embedding_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:11:05.778327+00:00
-- url     : https://prove2.me/theorems/19d56195-3423-5f5a-9e14-5421608f49d0
-- title:
--   Evaluation Equivalence: block embedding single
-- statement:
--   The Evaluation Equivalence construction uses the block embedding single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/BlockEmbeddingSkewHermitian.lean#L97-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/BlockEmbeddingSkewHermitian.lean#L97-L104

import Definitions.hex_97.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SIntEquiv
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
import Definitions.hex_a5.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Central
import Definitions.hex_7b.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_FromHC
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_31.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_BlockEmbeddingSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N TransportGeo
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.block_embedding_single (i j : Fin k) :
    emb0 k r (Matrix.single i j 1) = Matrix.single (StandardBasisEmbedding.eB k r i) (StandardBasisEmbedding.eB k r j) 1 := by sorry
