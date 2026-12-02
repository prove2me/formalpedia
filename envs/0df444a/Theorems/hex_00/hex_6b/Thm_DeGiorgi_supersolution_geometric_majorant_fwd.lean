-- Prove2me | Theorems.hex_00.hex_6b.Thm_DeGiorgi_supersolution_geometric_majorant_fwd
-- name    : DeGiorgi.supersolution_geometric_majorant_fwd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:20:29.120057+00:00
-- url     : https://prove2.me/theorems/006bde7a-a451-5d3e-a92b-2acb05625cce
-- title:
--   De Giorgi: supersolution geometric majorant fwd
-- statement:
--   The finite product of step constants in the forward iteration is bounded.
--
--   The key bound is:
--   ```
--   ∏ᵢ₌₀ᵐ step_i ≤ (C_Moser d * (Λp₀²/(1-q)² + 1)^{d/2})^{1/p₀}
--   ```
--   The crucial point: `1 - pₙ ≥ 1 - q > 0` for `n ≤ m` (since `pₘ = q`
--   is the largest exponent), so the `(1-p)` denominators stay bounded.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Iteration.lean#L275-L489
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Iteration.lean#L275-L489

import Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
import Definitions.hex_bc.hex_83.Def_DeGiorgi_Supersolutions_ForwardIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_geometric_majorant_fwd
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {q : ℝ} {m : ℕ}
    (hq : 0 < q) (hq1 : q < 1) :
    let p₀ := q * (moserChi d)⁻¹ ^ m
    ∏ i ∈ Finset.range (m + 1), superStepConstFwd (d := d) A p₀ i ≤
      (C_weakHarnack0 d * (A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) ^
        ((d : ℝ) / 2)) ^ (1 / p₀) := by sorry
