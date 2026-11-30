-- Prove2me | solution 1 for Auto.aux_finCast_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:03:22.629282+00:00
-- url     : https://prove2.me/submissions/5d9ef55e-531e-4a43-aff5-fa4a2eb579d4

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
namespace Auto
theorem _root_.solution {a b : ℕ} (e : a = b) (i : Fin a) :
    Fin.cast (congrArg Nat.succ e) i.succ = (Fin.cast e i).succ := by
  cases e
  rfl
end Auto
