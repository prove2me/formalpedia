-- Prove2me | Theorems.hex_0a.hex_3e.Thm_LateralTheory_E_LeafLinePf_ofCatMap_id
-- name    : LateralTheory.E.LeafLinePf.ofCatMap_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:14.219799+00:00
-- url     : https://prove2.me/theorems/0a3e570b-fd7c-5151-9e2b-0785b782d5d8
-- title:
--   Leaf Line Pf: of Cat Map id
-- statement:
--   The Leaf Line Pf construction uses the of Cat Map id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L49-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L49-L49

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf

theorem LateralTheory.E.LeafLinePf.ofCatMap_id (C : CommRingCat.{0} ⥤ Cat.{0,0}) : ofCatMap (𝟙 C) = 𝟙 _ := by sorry
