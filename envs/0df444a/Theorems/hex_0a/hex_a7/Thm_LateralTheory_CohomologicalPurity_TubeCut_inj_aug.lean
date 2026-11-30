-- Prove2me | Theorems.hex_0a.hex_a7.Thm_LateralTheory_CohomologicalPurity_TubeCut_inj_aug
-- name    : LateralTheory.CohomologicalPurity.TubeCut.inj_aug
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:08.507877+00:00
-- url     : https://prove2.me/theorems/0aa71ea5-3d81-4b6d-b5e7-247117460f6e
-- title:
--   Tube Cut: inj aug
-- statement:
--   The Tube Cut construction uses the inj aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L49-L55

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.inj_aug {J : Type} [SmallCategory J] (D : J ⥤ PSh) {Y : PSh} (c : ∀ j, D.obj j ⟶ Y) (hc : Coc D c)
    (n : SimplexCategoryᵒᵖ) (σ : Fin (n.unop.len + 1) ⥤ J) : inj D n σ ≫ (aug c hc).app n = c (σ.obj 0) := by sorry
