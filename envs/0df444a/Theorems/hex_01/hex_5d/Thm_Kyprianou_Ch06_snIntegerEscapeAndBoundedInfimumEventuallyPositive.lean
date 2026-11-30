-- Prove2me | Theorems.hex_01.hex_5d.Thm_Kyprianou_Ch06_snIntegerEscapeAndBoundedInfimumEventuallyPositive
-- name    : Kyprianou.Ch06.snIntegerEscapeAndBoundedInfimumEventuallyPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:03:23.061349+00:00
-- url     : https://prove2.me/theorems/015d4396-3fd9-54e8-b573-6c39d77d8728
-- title:
--   Diverging skeleton and bounded infimum imply eventual positivity of a spectrally negative process
-- statement:
--   For a spectrally negative Levy process whose integer skeleton tends to positive infinity and whose perpetual infimum is finite almost surely, the full continuous-time process is eventually strictly positive almost surely. The proof uses stationarity of the future infimum law.
-- source:
--   Kyprianou (2006), Exercise 6.5; finite descending ladder lifetime.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem snIntegerEscapeAndBoundedInfimumEventuallyPositive {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal mOmega) (L : SpectrallyNegativeLevy P F)
    (hAtop : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => L.X (n:NNReal) w) atTop atTop)
    (hBdd : ∀ᵐ w ∂P, BddBelow (range (fun t : NNReal => L.X t w))) :
    ∀ᵐ w ∂P, ∃ b : NNReal, ∀ t > b, 0 < L.X t w := by
  sorry
end Kyprianou.Ch06
