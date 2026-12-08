-- Prove2me | Theorems.hex_23.hex_cd.Thm_LoeffenRenaud2010_Bridges_finite_mean_far_negative_jump_envelope
-- name    : LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:02:27.110829+00:00
-- url     : https://prove2.me/theorems/23cd9564-1bbb-5544-88a8-85a934270077
-- title:
--   The negative jump tail away from zero has finite mass and first moment
-- statement:
--   Small-jump square integrability bounds the mass away from zero; the large-jump mean bounds the remaining first moment.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.finite_mean_far_negative_jump_envelope (ν : Measure ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤)
    (hmean : LoeffenRenaud2010.finiteMean ν) :
    ν (Iic (-δ)) < ⊤ ∧ IntegrableOn (fun y : ℝ => |y|) (Iic (-δ)) ν := by
  sorry
