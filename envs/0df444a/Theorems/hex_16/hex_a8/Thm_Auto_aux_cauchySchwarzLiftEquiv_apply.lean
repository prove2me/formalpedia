-- Prove2me | Theorems.hex_16.hex_a8.Thm_Auto_aux_cauchySchwarzLiftEquiv_apply
-- name    : Auto.aux_cauchySchwarzLiftEquiv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:29.060924+00:00
-- url     : https://prove2.me/theorems/16a87cfe-4e1b-50db-b6eb-ffd62b43c359
-- title:
--   Auto: aux cauchy Schwarz Lift Equiv apply
-- statement:
--   The explicit coordinates of `aux_cauchySchwarzLiftEquiv`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L799-L805
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L799-L805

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

theorem Auto.aux_cauchySchwarzLiftEquiv_apply (k : ℕ)
    (y : RealVector (k + 1) × RealVector (k + 1)) :
    aux_cauchySchwarzLiftEquiv k y =
      ((fun i => y.1 i.castSucc, fun i => y.2 i.castSucc),
        (y.1 (Fin.last k), y.2 (Fin.last k))) := by sorry
