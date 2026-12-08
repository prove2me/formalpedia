-- Prove2me | Theorems.hex_37.hex_f4.Thm_LoeffenRenaud2010_Bridges_right_box_jump_commutation
-- name    : LoeffenRenaud2010.Bridges.right_box_jump_commutation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:57:10.683485+00:00
-- url     : https://prove2.me/theorems/37f4353a-5ea4-5cef-9f1a-b89def301f59
-- title:
--   The compensated jump generator commutes with right box averaging
-- statement:
--   Translate the spatial averaging interval, use the averaged first derivative in the compensation term, and exchange the time and jump integrals by Fubini.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal Interval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_box_jump_commutation (μ : Measure ℝ) [SFinite μ] (v : ℝ → ℝ)
    (hvI : ∀ a b, IntervalIntegrable v volume a b)
    (e : ℝ) (he : 0 < e) (x : ℝ)
    (hD : IntervalIntegrable (deriv v) volume (x+e) (x+2*e))
    (hJ : Integrable (fun p : ℝ × ℝ =>
      SpectrallyNegativeLevy.generatorIntegrand v (x+p.1) p.2)
      ((volume.restrict (Ioc e (2*e))).prod μ)) :
    let B := fun z => (∫ t in (z+e)..(z+2*e), v t)/e
    deriv B x = (∫ t in (x+e)..(x+2*e), deriv v t)/e →
    Integrable (SpectrallyNegativeLevy.generatorIntegrand B x) μ ∧
      (∫ y, SpectrallyNegativeLevy.generatorIntegrand B x y ∂μ) =
        (∫ t in e..(2*e), (∫ y, SpectrallyNegativeLevy.generatorIntegrand v (x+t) y ∂μ))/e := by
  sorry
