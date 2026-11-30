-- Prove2me | Theorems.hex_06.hex_51.Thm_Auto_reduction_rho_sigmaSq_reconstruct
-- name    : Auto.reduction_rho_sigmaSq_reconstruct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:43.161845+00:00
-- url     : https://prove2.me/theorems/06512ec7-cf0b-50ae-8026-ec2c7983f75f
-- title:
--   Auto: reduction rho sigma Sq reconstruct
-- statement:
--   The Auto construction uses the reduction rho sigma Sq reconstruct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L385-L409
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L385-L409

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.reduction_rho_sigmaSq_reconstruct
    (D : ReductionData) (h : ℕ) (j : ℤ) :
    realConvolution (rhoKernel 2 D.a h j)
      (realConvolution (reductionSigma D h j) (reductionSigma D h j)) =
      fun x => standardBumpRescale (rhoLowerScale D.a h j) x -
        standardBumpRescale (rhoUpperScale D.a h j) x := by sorry
