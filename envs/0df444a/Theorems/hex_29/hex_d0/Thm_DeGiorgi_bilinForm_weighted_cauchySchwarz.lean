-- Prove2me | Theorems.hex_29.hex_d0.Thm_DeGiorgi_bilinForm_weighted_cauchySchwarz
-- name    : DeGiorgi.bilinForm_weighted_cauchySchwarz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:06:33.837904+00:00
-- url     : https://prove2.me/theorems/29d00786-b3b9-506b-ab62-48f1c452fb12
-- title:
--   De Giorgi: bilin Form weighted cauchy Schwarz
-- statement:
--   Weighted Cauchy-Schwarz inequality for the bilinear form.
--
--   For any `f : E → ℝ` serving as a weight function:
--   ```
--   |∫ f · ⟪A∇u, ∇v⟫| ≤ (∫ f² · ⟪A∇u, ∇u⟫)^{1/2} · (Λ · ∫ ‖∇v‖²)^{1/2}
--   ```
--   This follows from the pointwise bound `|⟪Aξ, η⟫|² ≤ ⟪Aξ,ξ⟫ · ⟪Aη,η⟫ ≤ ⟪Aξ,ξ⟫ · Λ‖η‖²`
--   (the first inequality is Cauchy-Schwarz for the A-inner product, the second is the upper bound).
--
--   This is the key tool for the absorption argument in Moser iteration.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/WeightedEstimates.lean#L223-L364
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/WeightedEstimates.lean#L223-L364

import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Definitions.hex_af.hex_d9.Def_DeGiorgi_WeakFormulation_WeightedEstimates
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.bilinForm_weighted_cauchySchwarz
    {Ω : Set E}
    {u v : E → ℝ} {f : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu : MemW1pWitness 2 u Ω) (hv : MemW1pWitness 2 v Ω)
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hf_sq_int : Integrable (fun x => f x ^ 2 *
        bilinFormIntegrandOfCoeff A hu hu x) (volume.restrict Ω)) :
    (∫ x in Ω, f x * bilinFormIntegrandOfCoeff A hu hv x ∂volume) ^ 2 ≤
      (∫ x in Ω, f x ^ 2 * bilinFormIntegrandOfCoeff A hu hu x ∂volume) *
        (A.Λ * ∫ x in Ω, ‖hv.weakGrad x‖ ^ (2 : ℕ) ∂volume) := by sorry
