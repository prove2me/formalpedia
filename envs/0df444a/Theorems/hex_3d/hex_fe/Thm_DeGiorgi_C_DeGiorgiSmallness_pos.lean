-- Prove2me | Theorems.hex_3d.hex_fe.Thm_DeGiorgi_C_DeGiorgiSmallness_pos
-- name    : DeGiorgi.C_DeGiorgiSmallness_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:34:22.266398+00:00
-- url     : https://prove2.me/theorems/3dfe563e-2d50-5609-9c03-110b8385544a
-- title:
--   De Giorgi: C De Giorgi Smallness pos
-- statement:
--   The De Giorgi construction uses the C De Giorgi Smallness pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L241-L250
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L241-L250

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.C_DeGiorgiSmallness_pos
    {K : ℝ} (hK : 0 < K) :
    0 < C_DeGiorgiSmallness d K := by sorry
