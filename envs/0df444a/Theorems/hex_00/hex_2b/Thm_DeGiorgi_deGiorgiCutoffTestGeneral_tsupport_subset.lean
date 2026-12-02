-- Prove2me | Theorems.hex_00.hex_2b.Thm_DeGiorgi_deGiorgiCutoffTestGeneral_tsupport_subset
-- name    : DeGiorgi.deGiorgiCutoffTestGeneral_tsupport_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:14.11169+00:00
-- url     : https://prove2.me/theorems/002b58ee-5af6-5c13-8f9f-703ad3e26b88
-- title:
--   De Giorgi: de Giorgi Cutoff Test General tsupport subset
-- statement:
--   The De Giorgi construction uses the de Giorgi Cutoff Test General tsupport subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L76-L80
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L76-L80

import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_31.hex_88.Def_DeGiorgi_WeakFormulation
import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.deGiorgiCutoffTestGeneral_tsupport_subset
    {Ω : Set E} {η u : E → ℝ} {k : ℝ}
    (hη_sub : tsupport η ⊆ Ω) :
    tsupport (deGiorgiCutoffTestGeneral η u k) ⊆ Ω := by sorry
