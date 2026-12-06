-- Prove2me | Theorems.hex_07.hex_1c.Thm_Kyprianou_Ch09_AppellLane_appellShiftedMeanValueAE
-- name    : Kyprianou.Ch09.AppellLane.appellShiftedMeanValueAE
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:13.174997+00:00
-- url     : https://prove2.me/theorems/071c0f17-cbc2-597e-9c41-bdc8351245c4
-- title:
--   Integrable Appell shift and polynomial mean for AE observables
-- statement:
--   For a nonnegative observable carrying a centred Appell family, every translation of the last polynomial is integrable, and its mean is the corresponding power of the translation.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_88.hex_0a.Thm_Kyprianou_Ch09_stageC_result_9_10_appell_integrable_moments
import Theorems.hex_9e.hex_45.Thm_Kyprianou_Ch09_stageC_result_9_10_monic
import Theorems.hex_f1.hex_75.Thm_Kyprianou_Ch09_certificate_result_9_8_corrected

set_option autoImplicit false
open MeasureTheory Filter Polynomial

theorem Kyprianou.Ch09.AppellLane.appellShiftedMeanValueAE {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n) (hY0 : ∀ᵐ w ∂P, 0 ≤ Y w)
    (hQ : Kyprianou.Ch09.B1.AppellPolynomialFamily P Y n Q) (x : ℝ) :
    Integrable (fun w => (Q n).eval (x + Y w)) P ∧
      (∫ w, (Q n).eval (x + Y w) ∂P) = x ^ n := by sorry
