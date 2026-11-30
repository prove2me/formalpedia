-- Prove2me | Theorems.hex_16.hex_ba.Thm_Kyprianou_Ch06_spectrallyNegativeDescendingLadderHeightTripletV3
-- name    : Kyprianou.Ch06.spectrallyNegativeDescendingLadderHeightTripletV3
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T10:03:47.60808+00:00
-- url     : https://prove2.me/theorems/16ba119d-6546-43f1-8679-ff35389af96a
-- title:
--   Exercise 6.5 (corrected): descending ladder-height triplet
-- statement:
--   Retain both parts of Exercise 6.5. The descending characteristic exponent is the actual killed ladder-height transform for every complex argument in the closed right half-plane, and the descending jump measure is an admissible subordinator Lévy measure.
-- source:
--   Kyprianou (2006), Exercise 6.5, printed pp. 175–176; mathematical correction to the complex-transform and Lévy-measure hypotheses. Printed p. 176 Gaussian sign corrected consistently with (6.21) and the nonnegative descending-height convention.

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- Exercise 6.5: finite integrated negative jump tails, the
explicit Fourier exponent for the descending ladder-height process,
and the Levy measure, Gaussian drift and killing rate of that process
after a choice of maximum-local-time normalisation. -/
theorem spectrallyNegativeDescendingLadderHeightTripletV3
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Ldown : NNReal → Omega → NNReal)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (nuDesc : Measure NNReal)
    (driftDesc killDesc : NNReal)
    (hatKappa : Complex → Complex)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu)
    (hDescLocal : IsAdmissibleLocalTimeAtMaximum P F
      (fun t omega => -X t omega) Ldown)
    (hDescMeasure : nuDesc {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nuDesc) < ⊤)
    (hDescLaw : ∀ (t : NNReal) (beta : Complex), 0 ≤ beta.re →
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (-beta *
          (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * hatKappa beta))
    (hHatTriplet : ∀ beta : NNReal,
      hatKappa (↑(beta : Real) : Complex) =
        (↑((killDesc : Real) +
          (driftDesc : Real) * (beta : Real)) : Complex) +
        ↑((∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(beta : Real) * (y : Real)))
          ∂nuDesc).toReal)) :
    -- (i) Integrated negative-tail mass is finite
    ((∫⁻ x in Set.Iio (-1 : Real),
      nu (Set.Iio x) ∂volume) < ⊤) ∧
    -- (ii) Descending Fourier exponent, with its source sign convention
    (∃ c : Real, 0 < c ∧
      (∀ theta : Real,
        hatKappa (Complex.I * (↑theta : Complex)) =
          (↑c : Complex) *
            ((↑mu : Complex) +
              Complex.I * (↑(theta * (sigma2 : Real) / 2) : Complex) +
              ∫ x in Set.Iio (0 : Real),
                (1 - Complex.exp (Complex.I *
                   (↑(theta * x) : Complex))) *
                (↑((nu (Set.Iio x)).toReal) : Complex) ∂volume)) ∧
      -- A positive deterministic rescaling of local time makes the
      -- descending height jump law nu(-infinity,-y)dy and drift sigma2/2
      -- with killing rate mu
      (∀ A : Set NNReal, MeasurableSet A →
        nuDesc A =
          ENNReal.ofReal c *
            (∫⁻ y in A ∩ Set.Ioi (0 : NNReal),
              nu (Set.Iio (-(y : Real))) ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))) ∧
      (driftDesc : Real) = c * ((sigma2 : Real) / 2) ∧
      (killDesc : Real) = c * mu) := by
  sorry

end Kyprianou.Ch06
