-- Prove2me | solution 1 for Besicovitch.RationalInterval.neg_contains
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:06.882666+00:00
-- url     : https://prove2.me/submissions/182185fa-5938-45bb-9f72-1c8c44ca43d3

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RationalInterval
namespace Besicovitch.RationalInterval
theorem _root_.solution {I : RationalInterval} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  constructor <;> norm_num [Contains, neg] at hx ⊢ <;> linarith
end Besicovitch.RationalInterval
