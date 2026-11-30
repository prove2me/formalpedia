-- Prove2me | Theorems.hex_22.hex_ee.Thm_LateralTheory_KummerTheory_FivePf_natap
-- name    : LateralTheory.KummerTheory.FivePf.natap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:03.064734+00:00
-- url     : https://prove2.me/theorems/22ee5aa6-aa86-5d18-94f3-ba5f01ed30e0
-- title:
--   Five Pf: natap
-- statement:
--   The Five Pf construction uses the natap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean#L15-L18

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_d9.hex_b7.Def_Development_EtaleCohomology_KummerTheory_FivePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.FivePf
open LateralTheory.KummerTheory.ContCut
variable {K : Type 1} [Category.{0} K]

theorem LateralTheory.KummerTheory.FivePf.natap {F G : K ⥤ AddCommGrpCat.{1}} (α : F ⟶ G) {k k' : K} (h : k ⟶ k') (x : F.obj k) :
    (α.app k').hom ((F.map h).hom x) = (G.map h).hom ((α.app k).hom x) := by sorry
