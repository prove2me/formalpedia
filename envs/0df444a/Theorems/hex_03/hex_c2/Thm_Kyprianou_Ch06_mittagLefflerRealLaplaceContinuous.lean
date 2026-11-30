-- Prove2me | Theorems.hex_03.hex_c2.Thm_Kyprianou_Ch06_mittagLefflerRealLaplaceContinuous
-- name    : Kyprianou.Ch06.mittagLefflerRealLaplaceContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T09:33:14.759171+00:00
-- url     : https://prove2.me/theorems/03c2f43b-f2f0-5340-b403-dbf2f2c4a77c
-- title:
--   Mittag-Leffler series continuity and real Laplace integral
-- statement:
--   For positive order and nonnegative argument coefficient, the Mittag-Leffler time profile is continuous on the nonnegative half-line, integrable after exponential weighting above the convergence threshold, and has the classical rational-power Laplace transform.
-- source:
--   FractionalCalc.laplace_mittagLefflerOne; local uniform convergence from a lower bound on the Gamma integral.

import Definitions.hex_0f.hex_c5.Def_FractionalCalc_mittagLeffler
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set Filter FractionalCalc
open scoped ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem mittagLefflerRealLaplaceContinuous (rho theta : ℝ) (hrho : 0 < rho) (htheta : 0 ≤ theta) :
    let g := fun t : ℝ => mittagLefflerOne rho (-theta * t^rho)
    ContinuousOn g (Ici 0) ∧
    ∀ p : ℝ, theta ^ (1/rho) < p →
      IntegrableOn (fun t => Real.exp (-p*t) * g t) (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), Real.exp (-p*t) * g t) =
        p ^ (rho-1) / (p^rho + theta) := by
  sorry
end Kyprianou.Ch06
