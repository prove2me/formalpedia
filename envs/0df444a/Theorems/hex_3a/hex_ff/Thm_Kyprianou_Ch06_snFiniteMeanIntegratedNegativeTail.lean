-- Prove2me | Theorems.hex_3a.hex_ff.Thm_Kyprianou_Ch06_snFiniteMeanIntegratedNegativeTail
-- name    : Kyprianou.Ch06.snFiniteMeanIntegratedNegativeTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:34:28.541179+00:00
-- url     : https://prove2.me/theorems/3aff2c48-ab26-575d-9ed8-a49292b042d5
-- title:
--   Finite mean implies finite integrated negative Lévy tail
-- statement:
--   Finite mean implies finite integrated negative Lévy tail
-- source:
--   Kyprianou (2006), Exercise 6.5, printed pp. 175–176; mathematical correction to the complex-transform and Lévy-measure hypotheses. Printed p. 176 Gaussian sign corrected consistently with (6.21) and the nonnegative descending-height convention.; exact component of Kyprianou.Ch06.spectrallyNegativeDescendingLadderHeightTripletV3

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem snFiniteMeanIntegratedNegativeTail
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu) :
    ((∫⁻ x in Set.Iio (-1 : Real),
      nu (Set.Iio x) ∂volume) < ⊤) := by
  sorry

end Kyprianou.Ch06
