-- Prove2me | Theorems.hex_38.hex_ec.Thm_Auto_aux_phiJ_p_zero_of_not_ann3
-- name    : Auto.aux_phiJ_p_zero_of_not_ann3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:52:44.150562+00:00
-- url     : https://prove2.me/theorems/38ec0a23-d082-5cdd-b5fe-9b21690810de
-- title:
--   Auto: aux phi J p zero of not ann3
-- statement:
--   The Auto construction uses the aux phi J p zero of not ann3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2285-L2297
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2285-L2297

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_phiJ_p_zero_of_not_ann3
    (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 2) => (Psi x : ℂ))) ⊆
        Auto.aux_productSet
          (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)))
    (xi : ℝ) (hx : xi ∉ Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3)) :
    aux_phiJ_p Psi xi = 0 := by sorry
