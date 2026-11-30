-- Prove2me | Theorems.hex_03.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_parts
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.parts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:24:21.801594+00:00
-- url     : https://prove2.me/theorems/03af0a8c-d911-5a48-9826-921db494604e
-- title:
--   Evaluation Equivalence: parts
-- statement:
--   The Evaluation Equivalence construction uses the parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/LFSingleNe.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/LFSingleNe.lean#L21-L41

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvaluationEquivalence.parts (Z : Mat k r) :
    let S := Hpk k r * Zᴴ * Hpk k r
    let Y1 := (1 / 2 : ℂ) • (Z + (-1 : ℂ) • S)
    let Y2 := (-Complex.I / 2) • (Z + (1 : ℂ) • S)
    Hpk k r * Y1ᴴ * Hpk k r = -Y1 ∧ Hpk k r * Y2ᴴ * Hpk k r = -Y2 ∧ Z = Y1 + Complex.I • Y2 := by sorry
