-- Prove2me | Theorems.hex_40.hex_41.Thm_DeGiorgi_linfty_subsolution_DeGiorgi_ae_of_unitBall_initial_energy_smallness
-- name    : DeGiorgi.linfty_subsolution_DeGiorgi_ae_of_unitBall_initial_energy_smallness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:35:13.754361+00:00
-- url     : https://prove2.me/theorems/4041d0f2-1e19-5fb0-8ead-82e358cd3c0f
-- title:
--   De Giorgi: linfty subsolution De Giorgi ae of unit Ball initial energy smallness
-- statement:
--   Unit-ball smallness packaging for the De Giorgi endpoint.
--
--   This is the direct successor to the raw `hsmall`-based theorem: instead of
--   assuming a bound on the abstract initial De Giorgi energy `A₀`, it is enough to
--   assume the same recurrence threshold for the concrete unit-ball quantity
--   `∫_{B₁} (u₊)^2`. The radius/level bookkeeping then supplies the `A₀` bound
--   automatically.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1081-L1115
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Linfty.lean#L1081-L1115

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

theorem DeGiorgi.linfty_subsolution_DeGiorgi_ae_of_unitBall_initial_energy_smallness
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
    (hsmall0 :
      ∫ x in Metric.ball x₀ 1, |max (u x) 0| ^ 2 ∂volume ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (1 / 2 : ℝ))),
      max (u x) 0 ≤ lamStar := by sorry
