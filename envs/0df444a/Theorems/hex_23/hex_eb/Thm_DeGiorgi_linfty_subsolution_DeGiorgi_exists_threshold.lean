-- Prove2me | Theorems.hex_23.hex_eb.Thm_DeGiorgi_linfty_subsolution_DeGiorgi_exists_threshold
-- name    : DeGiorgi.linfty_subsolution_DeGiorgi_exists_threshold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:35:42.154901+00:00
-- url     : https://prove2.me/theorems/23eb978e-17a7-51a2-86f9-658fb15426dc
-- title:
--   De Giorgi: linfty subsolution De Giorgi exists threshold
-- statement:
--   Existence of a threshold realizing the De Giorgi `L∞` estimate.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1231-L1290
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1231-L1290

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.linfty_subsolution_DeGiorgi_exists_threshold
    (hd : 2 < (d : ℝ))
    (A : EllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsub : IsSubsolution A u)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume) :
    ∃ lamStar : ℝ,
      0 < lamStar ∧
      C_DeGiorgi_subsolution d A *
        Real.sqrt (∫ x in Metric.ball (0 : E) 1, |max (u x) 0| ^ 2 ∂volume) ≤
          lamStar ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        max (u x) 0 ≤ lamStar := by sorry
