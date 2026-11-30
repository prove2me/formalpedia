-- Prove2me | Theorems.hex_06.hex_96.Thm_Scott1980_Neighborhood_Exercise722_diffNFA_evalFrom
-- name    : Scott1980.Neighborhood.Exercise722.diffNFA_evalFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:43:57.263684+00:00
-- url     : https://prove2.me/theorems/06963ead-2b92-57a7-99bb-22e492ddeece
-- title:
--   Exercise722: diff NFA eval From
-- statement:
--   The Exercise722 construction uses the diff NFA eval From property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L277-L287
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L277-L287

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.diffNFA_evalFrom (e1 e2 : SExpr) (w : List Bool)
    (S1 : Finset (autState e1)) (S2 : Finset (autState e2)) :
    (diffNFA e1 e2).evalFrom {(S1, S2)} w =
      {(w.foldl (stepFin e1) S1, w.foldl (stepFin e2) S2)} := by sorry
