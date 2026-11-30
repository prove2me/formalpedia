-- Prove2me | Theorems.hex_40.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_simple_of
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.simple_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:24:25.20866+00:00
-- url     : https://prove2.me/theorems/400b49f0-b987-5cd8-b1e9-89de624f3a01
-- title:
--   Evaluation Equivalence: simple of
-- statement:
--   The Evaluation Equivalence construction uses the simple of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/LFSingleNe.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/LFSingleNe.lean#L78-L85

import Definitions.hex_31.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_BlockEmbeddingSkewHermitian
import Definitions.hex_bd.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_LFSingleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence
open Formalism.QuantumDeterminants ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.simple_of {a b : Fin (2 * r + k + 1)} {p : Fin r} :
    (a = eI k r p ∧ b = nxt k r p → Simple k r a b) ∧
      (flipB k r b = eI k r p ∧ flipB k r a = nxt k r p → Simple k r a b) := by sorry
