-- Prove2me | Theorems.hex_38.hex_f8.Thm_Auto_aux_lintegral_prod_le_eLpNorm_fintype
-- name    : Auto.aux_lintegral_prod_le_eLpNorm_fintype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:21.603137+00:00
-- url     : https://prove2.me/theorems/38f8f51d-0163-4dd5-8459-f1f656fdf126
-- title:
--   Auto: aux lintegral prod le e Lp Norm fintype
-- statement:
--   Auxiliary finite-product Hölder inequality for non-negative extended-real
--   functions.  The cube Brascamp--Lieb estimate uses this exact version after
--   putting the common outer power into every corner factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L72-L107
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L72-L107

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

theorem Auto.aux_lintegral_prod_le_eLpNorm_fintype {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (μ : Measure α) (hι : 0 < Fintype.card ι)
    (f : ι → α → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ) :
    ∫⁻ x, ∏ i, f i x ∂μ ≤ ∏ i, eLpNorm (f i) (Fintype.card ι : ℝ≥0∞) μ := by sorry
