-- Prove2me | Theorems.hex_07.hex_b4.Thm_MeasureTheory_integral_posSimplexFin_snoc
-- name    : MeasureTheory.integral_posSimplexFin_snoc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:13:27.361399+00:00
-- url     : https://prove2.me/theorems/07b4ffae-6a79-548c-a82e-82ba3e1733a2
-- title:
--   Measure Theory: integral pos Simplex Fin snoc
-- statement:
--   Fubini with the last free coordinate integrated first.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L103-L151
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean#L103-L151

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

theorem MeasureTheory.integral_posSimplexFin_snoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin (n + 1) → ℝ) → E) (hg : IntegrableOn g (posSimplexFin (n + 1) 1)) :
    ∫ v in posSimplexFin (n + 1) 1, g v =
      ∫ v in posSimplexFin n 1, ∫ t in Set.Icc 0 (1 - ∑ k, v k), g (Fin.snoc v t) := by sorry
