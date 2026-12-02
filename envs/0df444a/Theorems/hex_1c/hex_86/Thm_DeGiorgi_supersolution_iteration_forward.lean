-- Prove2me | Theorems.hex_1c.hex_86.Thm_DeGiorgi_supersolution_iteration_forward
-- name    : DeGiorgi.supersolution_iteration_forward
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:20:27.778825+00:00
-- url     : https://prove2.me/theorems/1c8660d0-054c-5a46-921d-9d94632a768b
-- title:
--   De Giorgi: supersolution iteration forward
-- statement:
--   Finite iteration of the forward low-power one-step bound.
--
--   Given target `q ∈ (0,1)` and base exponent `p₀ = q χ^{-m}`, iterate
--   `supersolution_preMoser_forward` `m+1` steps to go from
--   `L^{p₀}(B₁)` to `L^{qχ}(B_{r_{m+1}})`. The exponents `pₙ` stay below 1
--   since `pₘ = q < 1` and the sequence is increasing.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Iteration.lean#L56-L152
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Iteration.lean#L56-L152

import Definitions.hex_2e.hex_b6.Def_DeGiorgi_Supersolutions_ForwardIteration_OneStep
import Definitions.hex_bc.hex_83.Def_DeGiorgi_Supersolutions_ForwardIteration_Iteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_iteration_forward
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {q : ℝ} {m : ℕ}
    (hq : 0 < q) (hq1 : q < 1)
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    let p₀ := q * (moserChi d)⁻¹ ^ m
    ∀ (_hpInt :
        IntegrableOn (fun x => |u x| ^ p₀)
          (Metric.ball (0 : E) 1) volume),
    ∀ n : ℕ, n ≤ m + 1 →
      IntegrableOn (fun x => |u x| ^ moserExponentSeq d p₀ n)
          (Metric.ball (0 : E) (moserRadius n)) volume ∧
        superIterNormFwd (d := d) (u := u) p₀ n ≤
          (∏ i ∈ Finset.range n, superStepConstFwd (d := d) A p₀ i) *
            superIterNormFwd (d := d) (u := u) p₀ 0 := by sorry
