-- Prove2me | Theorems.hex_34.hex_80.Thm_Scott1980_Neighborhood_Example62Regular_eventuallyPeriodic_iff_isRegular
-- name    : Scott1980.Neighborhood.Example62Regular.eventuallyPeriodic_iff_isRegular
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:29:52.039141+00:00
-- url     : https://prove2.me/theorems/348001d9-d569-53ea-bb38-6208a35ade17
-- title:
--   Example62 Regular: eventually Periodic iff is Regular
-- statement:
--   **Scott's closing claim, made precise (Example 6.2).** A tree's language `L_a` is a *regular
--   event* of automata theory **iff** the tree is eventually periodic. This is the Myhill–Nerode theorem
--   in disguise: the subtrees `aσ` are the left quotients `σ⁻¹ L_a` (`treeLang_select`), so "finitely many
--   subtrees" is "finitely many left quotients", which Myhill–Nerode equates with regularity.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L123-L128
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L123-L128

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.eventuallyPeriodic_iff_isRegular (a : Tree n) :
    EventuallyPeriodic a ↔ (treeLang a).IsRegular := by sorry
