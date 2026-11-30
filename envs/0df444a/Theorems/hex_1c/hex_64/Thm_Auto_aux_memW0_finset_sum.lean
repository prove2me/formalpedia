-- Prove2me | Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum
-- name    : Auto.aux_memW0_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:43:53.148065+00:00
-- url     : https://prove2.me/theorems/1c64a6d8-937b-4d75-aa39-50cb0a8d72bd
-- title:
--   Auto: aux mem W0 finset sum
-- statement:
--   Auxiliary finite-sum closure of `W₀`, used for the manuscript's finite sums
--   of kernel pieces.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L599-L621
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L599-L621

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

theorem Auto.aux_memW0_finset_sum {E ι : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] (s : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, MemW0 (f i)) :
    MemW0 (fun x => ∑ i ∈ s, f i x) := by sorry
