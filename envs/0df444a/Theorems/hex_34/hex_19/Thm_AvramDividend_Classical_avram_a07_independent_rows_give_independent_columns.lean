-- Prove2me | Theorems.hex_34.hex_19.Thm_AvramDividend_Classical_avram_a07_independent_rows_give_independent_columns
-- name    : AvramDividend.Classical.avram_a07_independent_rows_give_independent_columns
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:41:28.051133+00:00
-- url     : https://prove2.me/theorems/3419fc52-1df6-5ffb-881e-62d8f34f19f7
-- title:
--   Independent rows and entries imply independent column vectors
-- statement:
--   Flatten independent row vectors using the infinite product law, transpose the coordinates, and regroup them as independent column vectors.
-- source:
--   Original Avram intrinsic marked counts and Mathlib independent product laws.

import Mathlib.Probability.Independence.InfinitePi
open MeasureTheory ProbabilityTheory
noncomputable section

theorem AvramDividend.Classical.avram_a07_independent_rows_give_independent_columns
    {Ω I J E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : I → J → Ω → E) (hZ : ∀ i j, Measurable (Z i j))
    (hRows : iIndepFun (fun i ω j => Z i j ω) P)
    (hRow : ∀ i, iIndepFun (Z i) P) :
    iIndepFun (fun j ω i => Z i j ω) P := by sorry
