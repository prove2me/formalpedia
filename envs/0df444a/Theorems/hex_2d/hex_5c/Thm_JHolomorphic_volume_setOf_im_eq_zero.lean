-- Prove2me | Theorems.hex_2d.hex_5c.Thm_JHolomorphic_volume_setOf_im_eq_zero
-- name    : JHolomorphic.volume_setOf_im_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T16:04:16.569153+00:00
-- url     : https://prove2.me/theorems/2d5c9e9e-d95a-5a5e-97db-d7f93745b218
-- title:
--   The real axis is a Lebesgue null set in the complex plane
-- statement:
--   The real axis $\{z\in\mathbb C:\operatorname{Im}z=0\}$ has Lebesgue measure zero.
--
--   Role: lets statements about functions on the upper and lower open half-planes be combined into statements almost everywhere on $\mathbb C$.
--
--   **Formalization Note** Stated as `volume {z : ℂ | z.im = 0} = 0` for the Lebesgue measure `volume` on `ℂ`.
-- source:
--   Standard measure theory

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

namespace JHolomorphic

open MeasureTheory

/-- The real axis `{z : ℂ | Im z = 0}` has Lebesgue measure zero. -/
theorem volume_setOf_im_eq_zero : volume {z : ℂ | z.im = 0} = 0 := by
  sorry

end JHolomorphic
