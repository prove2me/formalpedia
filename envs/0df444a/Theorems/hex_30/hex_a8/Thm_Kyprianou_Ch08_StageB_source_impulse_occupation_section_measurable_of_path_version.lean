-- Prove2me | Theorems.hex_30.hex_a8.Thm_Kyprianou_Ch08_StageB_source_impulse_occupation_section_measurable_of_path_version
-- name    : Kyprianou.Ch08.StageB.source_impulse_occupation_section_measurable_of_path_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:59:56.239158+00:00
-- url     : https://prove2.me/theorems/30a864da-3dac-4029-997e-7a8ebc8f2dc8
-- title:
--   Actual impulse occupation section mass is measurable from a full-path version
-- statement:
--   If reserves and ruin of a measurable path version are jointly measurable and that version agrees with the original driver at all times almost surely, then the original actual killed impulse occupation section mass is measurable in time.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

open MeasureTheory Set Filter Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_impulse_occupation_section_measurable_of_path_version {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X X' : ℝ≥0 → Ω → ℝ) (x a d y : ℝ)
    (hPath : ∀ᵐ w ∂P, ∀ t : ℝ≥0, X t w = X' t w)
    (hV : Measurable (Function.uncurry (Kyprianou.Ch08.StageB.supImpulseReserve X' x a d)))
    (hτ : Measurable (Kyprianou.Ch08.StageB.supImpulseRuin X' x a d)) :
    Measurable (fun t : ℝ≥0 => P {w | (t:WithTop ℝ≥0) <
      Kyprianou.Ch08.StageB.supImpulseRuin X x a d w ∧
      a-y ≤ Kyprianou.Ch08.StageB.supImpulseReserve X x a d t w}) := by sorry
