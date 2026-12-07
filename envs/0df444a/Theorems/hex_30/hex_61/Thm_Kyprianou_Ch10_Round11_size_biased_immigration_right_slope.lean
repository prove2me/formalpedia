-- Prove2me | Theorems.hex_30.hex_61.Thm_Kyprianou_Ch10_Round11_size_biased_immigration_right_slope
-- name    : Kyprianou.Ch10.Round11.size_biased_immigration_right_slope
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T17:06:23.579915+00:00
-- url     : https://prove2.me/theorems/3061c5c6-decc-5098-a84f-191ce6b45217
-- title:
--   The size-biased immigration mechanism is the derivative of the mechanism minus its right slope at zero
-- statement:
--   The step of Lemma 10.13 that the source states as the derivative of the branching mechanism minus its right slope at zero. The right slope is written out, because the ordinary derivative at zero does not exist for the mechanism as a function of a real parameter: Real.toNNReal makes it constant on the negative half line, so the left derivative at zero is zero while the right slope is not. The predecessor card left the subtracted quantity as a free real parameter, which made the identity unsatisfiable.
-- source:
--   Kyprianou (2006), Chapter 10; round eleven correction and decomposition cards

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The size-biased immigration mechanism is the derivative of the mechanism at the
positive parameter, minus the right slope of the mechanism at zero.

The source states the conditioned law is a CBI law whose immigration mechanism is
the derivative of the branching mechanism minus its right slope at zero, and the
formalization splits that into the size-biased Levy measure and the formal
derivative of the mechanism. The right slope is written out as

    -(T.drift) - ∫ z·1{z≥1} ν(dz)

because the ordinary derivative at zero does not exist for the mechanism as a
function of a real parameter: Real.toNNReal makes it constant on the negative half
line, so the left derivative at zero is zero while the right slope is not.

The zero-parameter consistency of both halves is already machine-checked by
Kyprianou.Ch10.Round9.immigration_phi_zero and
Kyprianou.Ch10.Round9.size_biased_immigration_zero. -/

theorem Kyprianou.Ch10.Round11.size_biased_immigration_right_slope :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters) (θ : Kyprianou.Ch10.Time),
      0 < θ →
      Kyprianou.Ch10.StageDConditioning.sizeBiasedImmigration T θ =
        ENNReal.ofReal
          (deriv (fun r : ℝ => Kyprianou.Ch10.Mechanism.psi T (Real.toNNReal r))
            (θ : ℝ)
            - (-(T.drift : ℝ)
              - (∫⁻ z : Kyprianou.Ch10.Time,
                  (z : Kyprianou.Ch10.Mass) *
                    (if 1 ≤ z then (1 : Kyprianou.Ch10.Mass) else 0) ∂ T.jumps).toReal))
:= by
  sorry
