-- Prove2me | Theorems.hex_22.hex_ab.Thm_Kyprianou_Ch05_karamataMonoDensityAbelianV2
-- name    : Kyprianou.Ch05.karamataMonoDensityAbelianV2
-- status  : Open
-- author  : @daga2
-- created : 2026-12-03T01:06:49.916439+00:00
-- url     : https://prove2.me/theorems/22abee90-918b-5d7c-bf4b-ee40ae82bacb
-- title:
--   Theorem 5.14 V2, Abelian direction: density asymptotic implies cumulative asymptotic
-- statement:
--   Abelian direction of the repaired Theorem 5.14 (Kyprianou p. 127). If a nonnegative ultimately monotone density $u$ of a locally finite $U$ satisfies $u(x) \sim x^{\rho-1} L(x)/\Gamma(\rho)$ as $x \to \infty$, with $\rho > 0$ and $L$ slowly varying, then the cumulative mass $U([0,x]) \sim x^\rho L(x)/\Gamma(1+\rho)$. This is Karamata's theorem for integrals of regularly varying functions; monotonicity is not needed for this direction, but local finiteness is: without it, $u(t) = 1/t$ on $(0,1]$ gives density ratio $1$ with $U([0,x]) = \infty$.
-- source:
--   Kyprianou (2006), Fluctuations of Lévy Processes with Applications, first edition, Theorem 5.14, printed p. 127.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch05

/-- Theorem 5.14 V2, Abelian direction: a density asymptotic implies the
cumulative asymptotic, under local finiteness. Without `hFin` this is false
(`u(t) = 1/t` on `(0,1]`, `u = 1` on `[1,∞)` gives density ratio `1` but
`U([0,x]) = ∞`). -/
theorem karamataMonoDensityAbelianV2
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L)
    (hRho : 0 < rho)
    (hDensity : U =
      ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
        (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hEventuallyMonotone : UltimatelyMonotone u)
    (hFin : ∀ x : Real, U (Set.Icc 0 x) < ⊤) :
    (Tendsto
       (fun x : Real =>
         u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
       atTop (nhds 1)) →
    (Tendsto
       (fun x : Real =>
         (cumulativePotential U x).toReal /
           (x ^ rho * L x / Real.Gamma (1 + rho)))
       atTop (nhds 1)) := by
  sorry

end Kyprianou.Ch05
