-- Prove2me | Theorems.hex_35.hex_56.Thm_DeGiorgi_qualitative_bound_on_tsupport_of_subsolution
-- name    : DeGiorgi.qualitative_bound_on_tsupport_of_subsolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:45.934604+00:00
-- url     : https://prove2.me/theorems/3556aa89-3bdf-5bf9-8d5e-b7fa0a6342d7
-- title:
--   De Giorgi: qualitative bound on tsupport of subsolution
-- statement:
--   The De Giorgi construction uses the qualitative bound on tsupport of subsolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L444-L537
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L444-L537

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.qualitative_bound_on_tsupport_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {s : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ N0 : ℝ, 0 < N0 ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
        x ∈ tsupport η → max (u x) 0 ≤ N0 := by sorry
