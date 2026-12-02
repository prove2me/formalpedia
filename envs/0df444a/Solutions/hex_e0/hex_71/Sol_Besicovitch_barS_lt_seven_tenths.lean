-- Prove2me | solution 1 for Besicovitch.barS_lt_seven_tenths
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:39.049069+00:00
-- url     : https://prove2.me/submissions/9951f593-ae89-4193-afb2-16114a1f7e27

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : barS < 7 / 10 := by
  norm_num [barS, barC]
end Besicovitch
