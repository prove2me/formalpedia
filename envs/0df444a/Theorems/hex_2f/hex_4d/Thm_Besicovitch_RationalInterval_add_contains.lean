-- Prove2me | Theorems.hex_2f.hex_4d.Thm_Besicovitch_RationalInterval_add_contains
-- name    : Besicovitch.RationalInterval.add_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:13:55.231843+00:00
-- url     : https://prove2.me/theorems/2f4d77a9-5c90-5bf5-a051-3c06a36e99b4
-- title:
--   Rational Interval: add contains
-- statement:
--   The Rational Interval construction uses the add contains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L79-L81
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L79-L81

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

theorem Besicovitch.RationalInterval.add_contains {I J : RationalInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.add J).Contains (x + y) := by sorry
