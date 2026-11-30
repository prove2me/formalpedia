-- Prove2me | Theorems.hex_16.hex_8c.Thm_Kyprianou_Ch06_continuousStieltjesSupportCongruence
-- name    : Kyprianou.Ch06.continuousStieltjesSupportCongruence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:25:32.378298+00:00
-- url     : https://prove2.me/theorems/168cf535-b0b2-58f9-ae1a-5e1231e162c9
-- title:
--   Continuous increasing clocks with equal plateau intervals have equal support
-- statement:
--   Two continuous Stieltjes functions on nonnegative time have identical Stieltjes measure support if their constant intervals coincide.
-- source:
--   Kyprianou (2006), Definition 6.1, Exercise 6.6; Stieltjes support.

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousStieltjesSupportCongruence (f g : StieltjesFunction NNReal)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a b : NNReal, a ≤ b → (f a = f b ↔ g a = g b)) :
    f.measure.support = g.measure.support := by
  sorry
end Kyprianou.Ch06
