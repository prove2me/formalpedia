-- Prove2me | Theorems.hex_3f.hex_28.Thm_LateralTheory_CohomologicalPurity_Bd_LeafGen_of
-- name    : LateralTheory.CohomologicalPurity.Bd.LeafGen_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:54:39.695936+00:00
-- url     : https://prove2.me/theorems/3f28bdca-0547-5cb7-9a04-04e260388a20
-- title:
--   Bd: Leaf Gen of
-- statement:
--   The Bd construction uses the Leaf Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FreePMapMk.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/FreePMapMk.lean#L89-L92

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_74.hex_2b.Def_Development_EtaleCohomology_CohomologicalPurity_FreePMapMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd

theorem LateralTheory.CohomologicalPurity.Bd.LeafGen_of : LeafGen := by sorry
