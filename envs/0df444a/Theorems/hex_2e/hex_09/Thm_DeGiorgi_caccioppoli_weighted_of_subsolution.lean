-- Prove2me | Theorems.hex_2e.hex_09.Thm_DeGiorgi_caccioppoli_weighted_of_subsolution
-- name    : DeGiorgi.caccioppoli_weighted_of_subsolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:12.975058+00:00
-- url     : https://prove2.me/theorems/2e091d09-2cfc-50ed-866c-340c8b240aea
-- title:
--   De Giorgi: caccioppoli weighted of subsolution
-- statement:
--   PDE-facing weighted Caccioppoli inequality for the truncated subsolution
--   test `η² (u-k)₊`. The analytic core of the argument is isolated here for
--   downstream reuse.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L347-L633
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/Energy.lean#L347-L633

import Definitions.hex_2c.hex_c7.Def_DeGiorgi_DeGiorgiIteration_CutoffAdmissibility
import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.caccioppoli_weighted_of_subsolution
    {Ω : Set E}
    [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {u η : E → ℝ} {k : ℝ}
    (hsub : IsSubsolution A u)
    (hu : MemW1pWitness 2 u Ω)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hη_bound : ∀ x, |η x| ≤ C₀)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ C₁)
    (hη_admissible : MemW01p 2 (deGiorgiCutoffTestGeneral η u k) Ω) :
    ∫ x in Ω, η x ^ 2 * ‖hw_trunc.weakGrad x‖ ^ 2 ∂volume ≤
      4 * ellipticityRatio A *
        ∫ x in Ω, ‖fderiv ℝ η x‖ ^ 2 * |positivePartSub u k x| ^ 2 ∂volume := by sorry
