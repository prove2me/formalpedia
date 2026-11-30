-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.originalDriftTestsZeroOfInfiniteSmallTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:27:35.900627+00:00
-- url     : https://prove2.me/submissions/27c24228-2c57-447e-ba7c-7b1395253b19

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Pi : Measure Real)
    (hn : Kyprianou.Ch07.negativeIntegratedTail Pi 1 = ⊤)
    (hp : Kyprianou.Ch07.positiveIntegratedTail Pi 1 = ⊤) :
    Kyprianou.Ch07.negativeDriftTailTest Pi = 0 ∧
      Kyprianou.Ch07.positiveDriftTailTest Pi = 0 := by
  have hN (x : Real) (hx : 1 < x) : Kyprianou.Ch07.negativeIntegratedTail Pi x = ⊤ := by
    apply top_unique
    rw [← hn]
    exact lintegral_mono_set (Ioo_subset_Ioo_right hx.le)
  have hP (x : Real) (hx : 1 < x) : Kyprianou.Ch07.positiveIntegratedTail Pi x = ⊤ := by
    apply top_unique
    rw [← hp]
    exact lintegral_mono_set (Ioo_subset_Ioo_right hx.le)
  constructor
  · unfold Kyprianou.Ch07.negativeDriftTailTest
    rw [show (∫⁻ x in Ioi (1:Real), ENNReal.ofReal x /
        Kyprianou.Ch07.negativeIntegratedTail Pi x ∂Pi) =
        ∫⁻ _ in Ioi (1:Real), (0:ENNReal) ∂Pi by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [hN x hx,ENNReal.div_top]]
    simp
  · unfold Kyprianou.Ch07.positiveDriftTailTest
    rw [show (∫⁻ x in Iio (-1:Real), ENNReal.ofReal |x| /
        Kyprianou.Ch07.positiveIntegratedTail Pi |x| ∂Pi) =
        ∫⁻ _ in Iio (-1:Real), (0:ENNReal) ∂Pi by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      have hx' : x < -1 := hx
      have ha : 1 < |x| := by rw [abs_of_neg (by linarith)]; linarith
      rw [hP |x| ha,ENNReal.div_top]]
    simp
