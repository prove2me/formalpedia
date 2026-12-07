-- Prove2me | Theorems.hex_3d.hex_eb.Thm_Kyprianou_Ch10_Grey_equal_population_laplace_gives_same_transition
-- name    : Kyprianou.Ch10.Grey.equal_population_laplace_gives_same_transition
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:11:07.371203+00:00
-- url     : https://prove2.me/theorems/3deb9e62-3ce8-5461-80cc-ab94a0dcf58f
-- title:
--   Equal population Laplace transforms give the same extended transition kernel
-- statement:
--   Apply determining exponential moments to the two actual pushforward laws from each finite initial state. The infinite initial state is absorbed under both laws.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false
open MeasureTheory Kyprianou.Ch10
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Grey.equal_population_laplace_gives_same_transition {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : CSBPRaw Ω₁) (Z : CSBPRaw Ω₂)
    (h : ∀ x t q : Time, laplace Y x t q = laplace Z x t q) (t : Time) :
    extendedTransition Y t = extendedTransition Z t := by sorry
