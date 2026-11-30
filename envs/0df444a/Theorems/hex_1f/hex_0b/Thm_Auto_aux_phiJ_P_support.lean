-- Prove2me | Theorems.hex_1f.hex_0b.Thm_Auto_aux_phiJ_P_support
-- name    : Auto.aux_phiJ_P_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:51:22.139206+00:00
-- url     : https://prove2.me/theorems/1f0b9d42-aeeb-550e-89b7-85de994c4924
-- title:
--   Auto: aux phi J P support
-- statement:
--   The Auto construction uses the aux phi J P support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2272-L2283
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L2272-L2283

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

theorem Auto.aux_phiJ_P_support (Psi : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : EuclideanSpace ℝ (Fin 2) => (Psi x : ℂ))) ⊆
        Auto.aux_productSet
          (Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3))) :
    Function.support (aux_phiJ_P Psi) ⊆
      Auto.aux_annulusOne 1 ((2 : ℝ) ^ 3) := by sorry
