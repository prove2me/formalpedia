-- Prove2me | Theorems.hex_12.hex_84.Thm_DeGiorgi_deGiorgiRadius_lt_one
-- name    : DeGiorgi.deGiorgiRadius_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:22.076155+00:00
-- url     : https://prove2.me/theorems/128498e1-8c83-5b14-9370-3f0bb7f56ac3
-- title:
--   De Giorgi: de Giorgi Radius lt one
-- statement:
--   The De Giorgi construction uses the de Giorgi Radius lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L38-L41
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L38-L41

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.deGiorgiRadius_lt_one (n : ℕ) : deGiorgiRadius n < 1 := by sorry
