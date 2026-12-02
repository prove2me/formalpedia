-- Prove2me | Theorems.hex_1a.hex_e6.Thm_DeGiorgi_deGiorgiTail_sub
-- name    : DeGiorgi.deGiorgiTail_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:42.824456+00:00
-- url     : https://prove2.me/theorems/1ae6065c-6f32-554e-adff-74a59e93d116
-- title:
--   De Giorgi: de Giorgi Tail sub
-- statement:
--   The De Giorgi construction uses the de Giorgi Tail sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L199-L203
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L199-L203

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi

theorem DeGiorgi.deGiorgiTail_sub (n : ℕ) :
    deGiorgiTail n - deGiorgiTail (n + 1) = (1 / 2 : ℝ) ^ (n + 2) := by sorry
