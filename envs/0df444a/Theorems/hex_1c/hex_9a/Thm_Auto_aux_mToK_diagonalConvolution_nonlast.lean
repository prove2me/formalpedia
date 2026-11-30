-- Prove2me | Theorems.hex_1c.hex_9a.Thm_Auto_aux_mToK_diagonalConvolution_nonlast
-- name    : Auto.aux_mToK_diagonalConvolution_nonlast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:56:39.058432+00:00
-- url     : https://prove2.me/theorems/1c9a6a17-ede0-5102-982b-c864ffdd02a5
-- title:
--   Auto: aux m To K diagonal Convolution nonlast
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It proves the M-to-K convolution identity when
--   the shifted coordinate is nonfinal.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2514-L2587
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2514-L2587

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

theorem Auto.aux_mToK_diagonalConvolution_nonlast (d : ℕ) (j : Fin d)
    (rho : MKernel (d + 1)) (hrho : MemW0 rho)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    mToK (d + 1) (by omega) (diagonalConvolution rho j.castSucc phi) =
      fun z => ∫ q : ℝ, mToK (d + 1) (by omega) rho (z.1, z.2 - q) * phi q := by sorry
