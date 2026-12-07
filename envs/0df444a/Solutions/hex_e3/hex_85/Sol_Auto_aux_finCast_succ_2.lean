-- Prove2me | solution 2 for Auto.aux_finCast_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:41.989126+00:00
-- url     : https://prove2.me/submissions/49063891-0d19-4f07-bb0b-55068a3e1623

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
theorem solution {a b : ℕ} (e : a = b) (i : Fin a) :
    Fin.cast (congrArg Nat.succ e) i.succ = (Fin.cast e i).succ := by 
  rfl
