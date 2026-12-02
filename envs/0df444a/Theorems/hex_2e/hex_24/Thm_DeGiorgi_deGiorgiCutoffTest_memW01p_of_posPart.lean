-- Prove2me | Theorems.hex_2e.hex_24.Thm_DeGiorgi_deGiorgiCutoffTest_memW01p_of_posPart
-- name    : DeGiorgi.deGiorgiCutoffTest_memW01p_of_posPart
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:59.264253+00:00
-- url     : https://prove2.me/theorems/2e242ae2-2dc4-5635-a8f1-bc6a9fb31565
-- title:
--   De Giorgi: de Giorgi Cutoff Test mem W01p of pos Part
-- statement:
--   General cutoff admissibility theorem, parameterized by a positive-part
--   witness theorem. This packages the reusable cutoff argument while keeping the
--   localization argument in
--   `memW01p_of_memW1p_of_tsupport_subset`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L135-L158
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/CutoffAdmissibility.lean#L135-L158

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

theorem DeGiorgi.deGiorgiCutoffTest_memW01p_of_posPart
    {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u η : E → ℝ}
    (hw : MemW1pWitness 2 u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_comp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ Ω)
    (k : ℝ)
    (hpos :
      ∀ {v : E → ℝ},
        MemW1pWitness 2 v Ω →
          MemW1pWitness 2 (fun x => max (v x) 0) Ω) :
    MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω := by sorry
