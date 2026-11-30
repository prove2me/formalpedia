-- Prove2me | Theorems.hex_0c.hex_76.Thm_lintegral_posSimplex_split_pred
-- name    : lintegral_posSimplex_split_pred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:06.467235+00:00
-- url     : https://prove2.me/theorems/0c769a87-5622-5dd0-8873-6030a5731263
-- title:
--   lintegral pos Simplex split pred: lintegral pos Simplex split pred
-- statement:
--   Tonelli disintegration of a positive simplex after splitting along a decidable predicate.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Aggregation.lean#L28-L108
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Aggregation.lean#L28-L108

module
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section

theorem lintegral_posSimplex_split_pred {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (r : ℝ)
    (G : ({a : α // p a} → ℝ) × ({a : α // ¬p a} → ℝ) → ENNReal) (hG : Measurable G) :
    ∫⁻ x in posSimplex α r, G (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : α ↦ ℝ) p x) =
      ∫⁻ u in posSimplex {a : α // p a} r,
        ∫⁻ v in posSimplex {a : α // ¬p a} (r - ∑ i, u i), G (u, v) := by sorry
