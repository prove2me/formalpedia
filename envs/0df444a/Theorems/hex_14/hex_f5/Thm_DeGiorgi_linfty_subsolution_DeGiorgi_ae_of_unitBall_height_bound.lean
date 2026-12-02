-- Prove2me | Theorems.hex_14.hex_f5.Thm_DeGiorgi_linfty_subsolution_DeGiorgi_ae_of_unitBall_height_bound
-- name    : DeGiorgi.linfty_subsolution_DeGiorgi_ae_of_unitBall_height_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:35:14.747878+00:00
-- url     : https://prove2.me/theorems/14f5ccc2-e4b7-56a7-b767-fd80a3dedf1e
-- title:
--   De Giorgi: linfty subsolution De Giorgi ae of unit Ball height bound
-- statement:
--   Height-threshold version of the De Giorgi endpoint.
--
--   Once the PDE-facing one-step estimate is supplied, a lower bound for `lamStar`
--   of the form `C(d,K) * sqrt(∫_{B₁} (u₊)^2)` yields the a.e. half-ball `L∞`
--   bound.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1122-L1159
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1122-L1159

import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Definitions.hex_ee.hex_c1.Def_DeGiorgi_DeGiorgiIteration_Linfty
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.linfty_subsolution_DeGiorgi_ae_of_unitBall_height_bound
    {u : E → ℝ} {x₀ : E} {K lamStar : ℝ}
    (hd : 2 < (d : ℝ))
    (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hposInt :
      IntegrableOn (fun x => |max (u x) 0| ^ 2)
        (Metric.ball x₀ 1) volume)
    (hStarInt :
      IntegrableOn (fun x => |positivePartSub u lamStar x| ^ 2)
        (Metric.ball x₀ (1 / 2 : ℝ)) volume)
    (hAint :
      ∀ n,
        IntegrableOn (fun x => |positivePartSub u (deGiorgiLevel lamStar n) x| ^ 2)
          (Metric.ball x₀ (deGiorgiRadius n)) volume)
    (hpre :
      ∀ n,
        deGiorgiEnergySeq u x₀ lamStar (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          deGiorgiEnergySeq u x₀ lamStar n ^ (1 + 2 / (d : ℝ)))
    (hheight :
      C_DeGiorgiSmallness d K *
        Real.sqrt (∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume) ≤
          lamStar) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by sorry
