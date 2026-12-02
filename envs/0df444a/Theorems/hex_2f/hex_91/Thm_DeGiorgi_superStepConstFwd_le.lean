-- Prove2me | Theorems.hex_2f.hex_91.Thm_DeGiorgi_superStepConstFwd_le
-- name    : DeGiorgi.superStepConstFwd_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:20:27.667046+00:00
-- url     : https://prove2.me/theorems/2f91c7e4-0e66-59bf-b5e5-fa015d947965
-- title:
--   De Giorgi: super Step Const Fwd le
-- statement:
--   Each forward low-power step constant is bounded by a simpler expression.
--
--   The denominator `1 - pₙ` is controlled from below by `1 - q`, because along the
--   finite forward iteration we only use stages `n ≤ m` and then `pₙ ≤ q < 1`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Iteration.lean#L158-L265
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Iteration.lean#L158-L265

import Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
import Definitions.hex_bc.hex_83.Def_DeGiorgi_Supersolutions_ForwardIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.superStepConstFwd_le
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {q : ℝ} {m i : ℕ}
    (hq : 0 < q) (hq1 : q < 1)
    (hi : i ∈ Finset.range (m + 1)) :
    let p₀ := q * (moserChi d)⁻¹ ^ m
    superStepConstFwd (d := d) A p₀ i ≤
      (16 * C_MoserAnchor d * (A.1.Λ * p₀ ^ 2 / (1 - q) ^ 2 + 1) *
        (4 * moserChi d ^ 2) ^ i) ^
        (1 / moserExponentSeq d p₀ i) := by sorry
