-- Prove2me | solution 1 for Besicovitch.one_lt_barC_and_barC_lt_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:09.074961+00:00
-- url     : https://prove2.me/submissions/75e3a72f-bdbf-4013-af14-85d6a240fd18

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
theorem _root_.solution : 1 < barC ∧ barC < 2 := by
  constructor <;> norm_num [barC]
end Besicovitch
