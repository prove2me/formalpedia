-- Prove2me | Theorems.hex_3a.hex_e7.Thm_Real_gamma_add_nat_div_gamma_eq_ascPochhammer
-- name    : Real.gamma_add_nat_div_gamma_eq_ascPochhammer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:49.593964+00:00
-- url     : https://prove2.me/theorems/3ae7978a-e5e6-4f75-83b4-814294dd6715
-- title:
--   Real: gamma add nat div gamma eq asc Pochhammer
-- statement:
--   A quotient of gamma values separated by a natural number equals the corresponding rising
--   factorial.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L79-L90
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L79-L90

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
open Real

theorem Real.gamma_add_nat_div_gamma_eq_ascPochhammer
    (x : ℝ) (hx : 0 < x) (n : ℕ) :
    Gamma (x + n) / Gamma x = (ascPochhammer ℝ n).eval x := by sorry
