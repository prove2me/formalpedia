-- Prove2me | Theorems.hex_05.hex_b7.Thm_Auto_aux_finiteHolder_lintegral
-- name    : Auto.aux_finiteHolder_lintegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T18:06:44.069058+00:00
-- url     : https://prove2.me/theorems/05b7e86d-41b1-5851-8a34-a36137364590
-- title:
--   Auto: aux finite Holder lintegral
-- statement:
--   Auxiliary finite-product Hölder inequality.  This is the analytic core used after the
--   finite-dimensional affine coordinate changes in the cube and prism estimates: it turns the
--   product of the pulled-back factors into the product of their `Lᵖ` bounds.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L60-L65
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L60-L65

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_finiteHolder_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {m : ℕ} (f : Fin m → α → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ)
    (p : Fin m → ℝ) (hp : ∑ i, p i = 1) (hp_nonneg : ∀ i, 0 ≤ p i) :
    ∫⁻ x, ∏ i, (f i x) ^ p i ∂μ ≤ ∏ i, (∫⁻ x, f i x ∂μ) ^ p i := by sorry
