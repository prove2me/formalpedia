-- Prove2me | Theorems.hex_25.hex_c7.Thm_Auto_aux_realConvolution_to_doubleIntegral
-- name    : Auto.aux_realConvolution_to_doubleIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:01:25.909758+00:00
-- url     : https://prove2.me/theorems/25c747c1-4fab-552b-aa7f-958abb29ed71
-- title:
--   Auto: aux real Convolution to double Integral
-- statement:
--   Auxiliary for Proposition `Auto.doublyCauchySchwarzKernel_memW0`,
--    formalized as
--   `cauchySchwarzAtNMinusOne`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3052-L3141
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L3052-L3141

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_realConvolution_to_doubleIntegral
    (k : ℕ) (rho : KKernel k) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) (u : RealVector k × ℝ) :
    (∫ q : ℝ, rho (u.1, u.2 - q) * realConvolution phi phi q) =
      ∫ r : ℝ, ∫ s : ℝ, rho (u.1, u.2 - r - s) * phi r * phi s := by sorry
