-- Prove2me | Theorems.hex_39.hex_3c.Thm_Auto_aux_mToK_tensorSquareExtension_eq_positivity_nonlast
-- name    : Auto.aux_mToK_tensorSquareExtension_eq_positivity_nonlast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:47:01.620979+00:00
-- url     : https://prove2.me/theorems/393c3d70-9f8a-5be9-a02c-8d137e0ec7e0
-- title:
--   Auto: aux m To K tensor Square Extension eq positivity nonlast
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1327-L1443
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1327-L1443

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

theorem Auto.aux_mToK_tensorSquareExtension_eq_positivity_nonlast (d : ℕ)
    (i : Fin (d + 2)) (hi : i ≠ Fin.last (d + 1))
    (tildeM : MKernel (d + 1)) (htildeM : MemW0 tildeM)
    (phi : ℝ → ℝ) (hphi : MemW0 phi) :
    mToK (d + 2) (by omega) (tensorSquareExtension (d + 2) (by omega) i tildeM phi) =
      positivityKernel (d + 1) (mToK (d + 1) (by omega) tildeM) phi i := by sorry
