-- Prove2me | Theorems.hex_37.hex_31.Thm_GreedyUniformity_firstRelevant_center_map_armFlip
-- name    : GreedyUniformity.firstRelevant_center_map_armFlip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:07.935152+00:00
-- url     : https://prove2.me/theorems/37314d7e-26a0-5b57-b3b4-7be3f291c191
-- title:
--   Greedy Uniformity: first Relevant center map arm Flip
-- statement:
--   Being the first relevant vertex is preserved by every arm flip; the centre
--   is fixed by the flip.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L205-L237
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L205-L237

module
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.firstRelevant_center_map_armFlip
    (S D : Finset (Fin k))
    {order : List (MixedSpiderVertex k l)}
    (horder : IsVertexOrder order)
    (hfirst :
      firstInFinset (mixedSpiderRelevant (l := l) S)
        (mixedSpiderRelevant_nonempty S) order = center) :
    firstInFinset (mixedSpiderRelevant (l := l) S)
        (mixedSpiderRelevant_nonempty S)
        (order.map (mixedSpiderArmFlip (l := l) D)) = center := by sorry
