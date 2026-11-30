-- Prove2me | Theorems.hex_03.hex_1c.Thm_MeasureTheory_setLIntegral_prod_Icc_slice
-- name    : MeasureTheory.setLIntegral_prod_Icc_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:09:28.162247+00:00
-- url     : https://prove2.me/theorems/031c9438-0452-5ee4-b293-f37101e07885
-- title:
--   Measure Theory: set LIntegral prod Icc slice
-- statement:
--   Tonelli's theorem for the region between two graphs, in the closed-interval convention.
--   This is the `Icc` companion of `regionBetween`; see `measurableSet_region_between_cc`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L144-L158
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L144-L158

module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
set_option autoImplicit true
@[expose] public section
open MeasureTheory Set
public section
noncomputable section
open MeasureTheory
variable {α : Type*} [MeasurableSpace α]

theorem MeasureTheory.setLIntegral_prod_Icc_slice {μ : Measure α} [SFinite μ]
    {s : Set α} (hs : MeasurableSet s)
    {lo hi : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi)
    (f : α × ℝ → ENNReal)
    (hf : AEMeasurable f
      ((μ.prod volume).restrict {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)})) :
    ∫⁻ p in {p | p.1 ∈ s ∧ p.2 ∈ Icc (lo p.1) (hi p.1)}, f p ∂μ.prod volume =
      ∫⁻ x in s, ∫⁻ t in Icc (lo x) (hi x), f (x, t) ∂volume ∂μ := by sorry
