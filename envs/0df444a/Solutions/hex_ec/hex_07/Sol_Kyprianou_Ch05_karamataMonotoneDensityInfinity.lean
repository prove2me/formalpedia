-- Prove2me | solution 1 for Kyprianou.Ch05.karamataMonotoneDensityInfinity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @daga2
-- created : 2026-12-03T00:59:11.489021+00:00
-- url     : https://prove2.me/submissions/42f3f89f-dc46-4c68-ba9c-a2f894486d86
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_2f.hex_cd.Thm_Kyprianou_Ch05_karamataTauberianInfinity
import Theorems.hex_57.hex_8e.Thm_Kyprianou_Ch05_karamataMonoDensityAbelian
import Theorems.hex_02.hex_dc.Thm_Kyprianou_Ch05_karamataMonoDensityTauberian
open MeasureTheory Filter
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Theorem 5.14, p. 127: reduction to the Karamata Tauberian theorem at
infinity plus the two monotone-density directions. The Laplace side is
converted to a cumulative ratio by `karamataTauberianInfinity` (Theorem 5.13,
proved), and the cumulative ratio is converted to the density ratio by the
two children: the Abelian direction (density implies cumulative, Karamata's
theorem for integrals) and the Tauberian direction (cumulative plus ultimate
monotonicity implies density, the monotone-density sandwich). Without
monotonicity the Tauberian direction is false: narrow tall spikes keep the
Laplace and cumulative asymptotics while the density ratio blows up. -/
theorem solution
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtInfinity L)
    (hRho : 0 < rho)
    (hDensity : U =
      ((volume : Measure Real).restrict (Set.Ici 0)).withDensity
        (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hEventuallyMonotone : UltimatelyMonotone u) :
    (Tendsto
       (fun theta : Real =>
         (positiveLaplace U theta).toReal /
           (theta ^ (-rho) * L (1 / theta)))
       (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 1)) ↔
    (Tendsto
       (fun x : Real =>
         u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
       atTop (nhds 1)) := by
  have hcap : Set.Iio (0 : Real) ∩ Set.Ici (0 : Real) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨h1, h2⟩
    exact (not_lt_of_ge (show (0 : Real) ≤ x from h2)) (show x < 0 from h1)
  have hnull : ((volume : Measure Real).restrict (Set.Ici 0)) (Set.Iio (0 : Real)) = 0 := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Iio, hcap]
    simp
  have hSup : U (Set.Iio (0 : Real)) = 0 := by
    rw [hDensity]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _ hnull
  have hK := karamataTauberianInfinity U L rho hL hRho.le hSup
  constructor
  · intro hLap
    exact karamataMonoDensityTauberian U u L rho hL hRho hDensity hNonnegative
      hEventuallyMonotone (hK.mp hLap)
  · intro hDens
    exact hK.mpr
      (karamataMonoDensityAbelian U u L rho hL hRho hDensity hNonnegative
        hEventuallyMonotone hDens)
