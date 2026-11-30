-- Prove2me | Theorems.hex_08.hex_34.Thm_Auto_aux_tensorSquareExtensionEquiv_apply
-- name    : Auto.aux_tensorSquareExtensionEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:38:07.3881+00:00
-- url     : https://prove2.me/theorems/0834cb23-4a94-5695-9c9e-fe4c08e8135b
-- title:
--   Auto: aux tensor Square Extension Equiv apply
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L923-L928
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L923-L928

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

theorem Auto.aux_tensorSquareExtensionEquiv_apply (d : ℕ) (i : Fin (d + 1))
    (y : RealVector (d + 1) × RealVector (d + 1)) :
    aux_tensorSquareExtensionEquiv d i y =
      ((eraseVector i y.1, eraseVector i y.2), (y.1 i, y.2 i)) := by sorry
