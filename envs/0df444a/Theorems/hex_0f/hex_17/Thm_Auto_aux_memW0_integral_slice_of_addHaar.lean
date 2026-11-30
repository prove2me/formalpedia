-- Prove2me | Theorems.hex_0f.hex_17.Thm_Auto_aux_memW0_integral_slice_of_addHaar
-- name    : Auto.aux_memW0_integral_slice_of_addHaar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:56:44.196624+00:00
-- url     : https://prove2.me/theorems/0f17f97d-9197-5660-90f6-8bb74a18d414
-- title:
--   Auto: aux mem W0 integral slice of add Haar
-- statement:
--   Auxiliary finite-dimensional Haar-space fibre-integration theorem.  It is the form needed after
--   the explicit affine coordinate equivalences in the `K` and `M` kernel estimates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L674-L713
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L674-L713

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

theorem Auto.aux_memW0_integral_slice_of_addHaar {E F K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] [SFinite (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ProperSpace F]
    [MeasureSpace F] [BorelSpace F] [SFinite (volume : Measure F)]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {f : E × F → K} (hf : MemW0 f) :
    MemW0 (fun u : E => ∫ v, f (u, v)) := by sorry
