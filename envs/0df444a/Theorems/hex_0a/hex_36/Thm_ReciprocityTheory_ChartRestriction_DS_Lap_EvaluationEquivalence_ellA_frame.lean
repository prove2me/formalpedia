-- Prove2me | Theorems.hex_0a.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_ellA_frame
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.ellA_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:10:46.761848+00:00
-- url     : https://prove2.me/theorems/0a36b84d-f809-56a3-b396-1ff77d09376a
-- title:
--   Evaluation Equivalence: ell A frame
-- statement:
--   The Evaluation Equivalence construction uses the ell A frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/BlockEmbeddingSkewHermitian.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/BlockEmbeddingSkewHermitian.lean#L23-L43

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.ellA_frame {z : Fin (2 * r + k + 1) → ℂ} {g₀ : Mat k r} (hg : Formalism.MainNotions.S.IsFrameW k r z g₀)
    (hT : 0 < Tz k r z) (m : Mat k r) (p : Fin r) :
    Formalism.MainNotions.S.ellA k r z (g₀ * m * g₀⁻¹) p = kap k r z p * m (eI k r p) (nxt k r p) := by sorry
