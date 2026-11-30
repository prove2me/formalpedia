-- Prove2me | Theorems.hex_29.hex_fc.Thm_Auto_aux_real_eq_of_aux_fourierReal_eq
-- name    : Auto.aux_real_eq_of_aux_fourierReal_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:35:06.793538+00:00
-- url     : https://prove2.me/theorems/29fc4a6c-bbac-5566-a3ed-f6be31699c6f
-- title:
--   Auto: aux real eq of aux fourier Real eq
-- statement:
--   The Auto construction uses the aux real eq of aux fourier Real eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4287-L4325
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4287-L4325

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_real_eq_of_aux_fourierReal_eq (f g : ℝ → ℝ)
    (hf : MemW0 f) (hg : MemW0 g)
    (hfourierInt : Integrable (fun u => aux_fourierReal g u))
    (hfourier : ∀ u : ℝ, aux_fourierReal f u = aux_fourierReal g u) : f = g := by sorry
