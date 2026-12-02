-- Prove2me | Theorems.hex_17.hex_c3.Thm_Besicovitch_RationalInterval_mul_contains
-- name    : Besicovitch.RationalInterval.mul_contains
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:42.663154+00:00
-- url     : https://prove2.me/theorems/17c348c9-32f8-5c4b-9468-9915fb2a4888
-- title:
--   Rational Interval: mul contains
-- statement:
--   The Rational Interval construction uses the mul contains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L126-L129
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/RationalInterval.lean#L126-L129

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

theorem Besicovitch.RationalInterval.mul_contains {I J : RationalInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.mul J).Contains (x * y) := by sorry
