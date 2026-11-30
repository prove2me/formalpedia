-- Prove2me | Theorems.hex_3f.hex_71.Thm_Scott1980_Neighborhood_Exercise714_repred_exists_primrec_range
-- name    : Scott1980.Neighborhood.Exercise714.repred_exists_primrec_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:43.994947+00:00
-- url     : https://prove2.me/theorems/3f714e35-25ee-50e4-8df4-1ba5ea4b4070
-- title:
--   Exercise714: repred exists primrec range
-- statement:
--   **A non-empty recursively enumerable set is the range of a primitive recursive function.** This
--   is the precise content of Scott's prose after Definition 7.2 (*"there is a primitive recursive `r`
--   with `y = {Y_{r(i)}}`"*). Given a witness `a ∈ p` and the `{0,1}` decider `qc` of the relation `q`
--   underlying `p` (`p n ↔ ∃ i, q ⟨i,n⟩`), the function `r w := selectFn (isOne (qc w)) w.2 a` enumerates
--   `p`: on a code `w = ⟨i,n⟩` with `q ⟨i,n⟩` it returns `n`, otherwise it returns the fixed `a`. Its
--   range is exactly `p` (the fall-back `a` covers the codes that do not witness anything — this is where
--   non-emptiness is used).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise714.lean#L89-L114
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise714.lean#L89-L114

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise714
open NeighborhoodSystem Domain.Recursive Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise714.repred_exists_primrec_range {p : ℕ → Prop} (hp : REPred p) {a : ℕ} (ha : p a) :
    ∃ r : ℕ → ℕ, Nat.Primrec r ∧ ∀ n, p n ↔ ∃ i, r i = n := by sorry
