-- Prove2me | Theorems.hex_44.hex_56.Thm_Scott1980_Neighborhood_Exercise722_inter_eval
-- name    : Scott1980.Neighborhood.Exercise722.inter_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:52:26.644676+00:00
-- url     : https://prove2.me/theorems/44564978-ee56-5e50-8a49-7ac4121c3bae
-- title:
--   Exercise722: inter eval
-- statement:
--   The product DFA evaluates componentwise. (Choice-free; avoids mathlib's classical
--   `accepts_inter`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L157-L163
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L157-L163

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability

theorem Scott1980.Neighborhood.Exercise722.inter_eval {σ₁ σ₂ : Type} (M₁ : DFA Bool σ₁) (M₂ : DFA Bool σ₂) (w : List Bool) :
    (M₁.inter M₂).eval w = (M₁.eval w, M₂.eval w) := by sorry
