-- Prove2me | Theorems.hex_3e.hex_19.Thm_GreedyUniformity_mixedSpiderArmFlip_mem_relevant_iff
-- name    : GreedyUniformity.mixedSpiderArmFlip_mem_relevant_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:11:07.934291+00:00
-- url     : https://prove2.me/theorems/3e19aaad-3861-5c02-a1fd-28ddd51c0b4f
-- title:
--   Greedy Uniformity: mixed Spider Arm Flip mem relevant iff
-- statement:
--   Arm-endpoint flips preserve the relevant set, because each selected arm
--   contributes both endpoints and each unselected arm contributes neither.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L188-L201
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderRelevant.lean#L188-L201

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

theorem GreedyUniformity.mixedSpiderArmFlip_mem_relevant_iff
    (S D : Finset (Fin k)) (v : MixedSpiderVertex k l) :
    mixedSpiderArmFlip (l := l) D v ∈ mixedSpiderRelevant (l := l) S ↔
      v ∈ mixedSpiderRelevant (l := l) S := by sorry
