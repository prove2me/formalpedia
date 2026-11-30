-- Prove2me | Theorems.hex_02.hex_10.Thm_Scott1980_Neighborhood_primrec_curryStepCode
-- name    : Scott1980.Neighborhood.primrec_curryStepCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:14.264273+00:00
-- url     : https://prove2.me/theorems/02108099-666f-5dd4-890e-31345719c20e
-- title:
--   Neighborhood: primrec curry Step Code
-- statement:
--   The Neighborhood construction uses the primrec curry Step Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L119-L125
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean#L119-L125

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_99.hex_a3.Def_Scott1980_Neighborhood_Exercise716
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.primrec_curryStepCode {a e : ℕ → ℕ} (ha : Nat.Primrec a) (he : Nat.Primrec e) :
    Nat.Primrec (fun w => curryStepCode (a w) (e w)) := by sorry
