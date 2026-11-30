-- Prove2me | Theorems.hex_20.hex_eb.Thm_Scott1980_Neighborhood_Exercise724_deMorganT_isComputable
-- name    : Scott1980.Neighborhood.Exercise724.deMorganT_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:37:05.812122+00:00
-- url     : https://prove2.me/theorems/20eb4e41-4a90-53ef-8a47-190ac29aff46
-- title:
--   Exercise724: de Morgan T is Computable
-- statement:
--   **A deeper LUCID program is still computable.** `deMorganT f g := ¬(¬f ∧ ¬g)` on `(L→T)`,
--   built by composing/pairing the two lifted combinators above (De Morgan's law for the sequential
--   `and`); it is computable purely by the closure lemmas `comp_isComputable`/`paired_isComputable`,
--   **with no fresh recursion-theoretic argument needed** — exactly Scott's "conclude that programs in
--   LUCID define computable maps."
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1512-L1522
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1512-L1522

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
variable {β γ δ : Type*}

theorem Scott1980.Neighborhood.Exercise724.deMorganT_isComputable :
    IsComputableMap (prodPresentation LTpres LTpres) LTpres
      ((postcompose notT).comp (pointwiseBin andT)
        |>.comp (paired
          (postcompose notT |>.comp (proj₀ (funSpace L Example23.T) (funSpace L Example23.T)))
          (postcompose notT |>.comp (proj₁ (funSpace L Example23.T) (funSpace L Example23.T))))) := by sorry
