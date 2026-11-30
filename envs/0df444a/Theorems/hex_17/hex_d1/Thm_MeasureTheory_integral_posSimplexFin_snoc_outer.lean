-- Prove2me | Theorems.hex_17.hex_d1.Thm_MeasureTheory_integral_posSimplexFin_snoc_outer
-- name    : MeasureTheory.integral_posSimplexFin_snoc_outer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:55.259275+00:00
-- url     : https://prove2.me/theorems/17d1f901-b4f3-4b3c-8216-81e0605c9dad
-- title:
--   Measure Theory: integral pos Simplex Fin snoc outer
-- statement:
--   The same Fubini decomposition, with the separated coordinate integrated last.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L154-L203
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L154-L203

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open MeasureTheory

theorem MeasureTheory.integral_posSimplexFin_snoc_outer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin (n + 1) → ℝ) → E) (hg : IntegrableOn g (posSimplexFin (n + 1) 1)) :
    ∫ v in posSimplexFin (n + 1) 1, g v =
      ∫ t in Set.Icc (0 : ℝ) 1, ∫ v in posSimplexFin n (1 - t), g (Fin.snoc v t) := by sorry
