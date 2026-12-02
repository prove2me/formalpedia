-- Prove2me | Theorems.hex_06.hex_58.Thm_DeGiorgi_deGiorgiLevel_gap
-- name    : DeGiorgi.deGiorgiLevel_gap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:45.661464+00:00
-- url     : https://prove2.me/theorems/0658e8a9-a2ec-5c39-b06d-87bac4663b98
-- title:
--   De Giorgi: de Giorgi Level gap
-- statement:
--   The De Giorgi construction uses the de Giorgi Level gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L217-L225
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Recurrence.lean#L217-L225

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi

theorem DeGiorgi.deGiorgiLevel_gap {lamStar : ℝ} (n : ℕ) :
    deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n =
      lamStar * (1 / 2 : ℝ) ^ (n + 2) := by sorry
