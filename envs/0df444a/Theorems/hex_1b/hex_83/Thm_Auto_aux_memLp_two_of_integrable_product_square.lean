-- Prove2me | Theorems.hex_1b.hex_83.Thm_Auto_aux_memLp_two_of_integrable_product_square
-- name    : Auto.aux_memLp_two_of_integrable_product_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:41.801565+00:00
-- url     : https://prove2.me/theorems/1b83bd7a-4320-5a68-a652-e888950f3946
-- title:
--   Auto: aux mem Lp two of integrable product square
-- statement:
--   Auxiliary Fubini-to-`L²` principle for the A-side of Proposition
--   `Auto.singlyCancellativeKernel_memW0`.  It is used by
--   `aux_memLp_singlyCancellativeCSRawA_of_integrable_source`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5505-L5520
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L5505-L5520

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

theorem Auto.aux_memLp_two_of_integrable_product_square
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (a : P → ℝ → ℝ)
    (ha : AEStronglyMeasurable (fun p => ∫ r : ℝ, a p r) μ)
    (hH : Integrable (fun q : P × (ℝ × ℝ) =>
      a q.1 q.2.1 * a q.1 q.2.2) (μ.prod volume)) :
    MemLp (fun p => ∫ r : ℝ, a p r) 2 μ := by sorry
