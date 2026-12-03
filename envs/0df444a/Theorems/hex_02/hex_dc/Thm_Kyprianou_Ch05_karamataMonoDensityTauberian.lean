-- Prove2me | Theorems.hex_02.hex_dc.Thm_Kyprianou_Ch05_karamataMonoDensityTauberian
-- name    : Kyprianou.Ch05.karamataMonoDensityTauberian
-- status  : Open
-- author  : @daga2
-- created : 2026-12-03T00:48:31.760182+00:00
-- url     : https://prove2.me/theorems/02dc6b14-d65c-55bb-9ca8-277743e17e5d
-- title:
--   Theorem 5.14, Tauberian direction: cumulative asymptotic plus monotonicity implies density asymptotic
-- statement:
--   Tauberian direction of Theorem 5.14 (Kyprianou p. 127). If the cumulative mass $U([0,x]) \sim x^\rho L(x)/\Gamma(1+\rho)$ as $x \to \infty$, with $\rho > 0$ and $L$ slowly varying, and the density $u$ is ultimately monotone, then $u(x) \sim x^{\rho-1} L(x)/\Gamma(\rho)$. The proof is the classical monotone-density sandwich on $[x, \lambda x]$ with $\lambda \to 1^+$. Without monotonicity this direction is false: narrow tall spikes keep the Laplace and cumulative asymptotics while the density ratio blows up.
-- source:
--   Kyprianou (2006), Fluctuations of Lévy Processes with Applications, first edition, Theorem 5.14, printed p. 127.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05

/-- Theorem 5.14, Tauberian direction: a cumulative asymptotic plus ultimate
monotonicity implies the density asymptotic (monotone-density theorem). -/
theorem karamataMonoDensityTauberian
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L)
    (hRho : 0 < rho)
    (hDensity : U =
      ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
        (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hEventuallyMonotone : UltimatelyMonotone u) :
    (Tendsto
       (fun x : Real =>
         (cumulativePotential U x).toReal /
           (x ^ rho * L x / Real.Gamma (1 + rho)))
       atTop (nhds 1)) →
    (Tendsto
       (fun x : Real =>
         u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
       atTop (nhds 1)) := by
  sorry

end Kyprianou.Ch05
