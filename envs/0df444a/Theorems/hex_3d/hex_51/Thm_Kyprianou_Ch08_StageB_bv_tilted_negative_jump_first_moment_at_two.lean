-- Prove2me | Theorems.hex_3d.hex_51.Thm_Kyprianou_Ch08_StageB_bv_tilted_negative_jump_first_moment_at_two
-- name    : Kyprianou.Ch08.StageB.bv_tilted_negative_jump_first_moment_at_two
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:14:11.783636+00:00
-- url     : https://prove2.me/theorems/3d519b0b-a3b2-5e0a-89f1-7f5395bb4615
-- title:
--   Tilt-two first negative jump moment of a bounded-variation Lévy process
-- statement:
--   For a bounded-variation spectrally negative Lévy process with differentiable exponent at two, the first negative jump moment tilted by two equals its physical drift minus its exponent derivative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_95.hex_2c.Thm_AvramDividend_Classical_bv_exponent_negative_jump_deficit_exact
import Theorems.hex_68.hex_41.Thm_AvramDividend_Classical_avram_redux14_original_bv_levy_exp_deficit_integrable
import Theorems.hex_ab.hex_7d.Thm_AvramDividend_Classical_esscher_large_negative_first_moment_integrable
import Theorems.hex_51.hex_0a.Thm_Kyprianou_Ch08_StageB_tilted_deficit_derivative_first_moment_at_two

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch08.StageB

/-- At the positive tilt two, the tilted first negative jump moment
is the physical BV drift minus the derivative of the exponent. -/

theorem Kyprianou.Ch08.StageB.bv_tilted_negative_jump_first_moment_at_two {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (hBV : X.BoundedVariation)
    (hLarge : X.ν (Iic (-1 : ℝ)) < ⊤)
    (m : ℝ) (hm : HasDerivAt X.ψ m 2) :
    (∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (2 * z)) * ENNReal.ofReal (-z) ∂X.ν) =
      ENNReal.ofReal (X.drift - m) := by sorry
