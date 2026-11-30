-- Prove2me | Theorems.hex_46.hex_44.Thm_LateralTheory_CohomologicalPurity_TubeCut_sch_isPullback
-- name    : LateralTheory.CohomologicalPurity.TubeCut.sch_isPullback
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:40.957562+00:00
-- url     : https://prove2.me/theorems/46448cdb-c2b1-514d-ba89-a55679a7971e
-- title:
--   Tube Cut: sch is Pullback
-- statement:
--   The Tube Cut construction uses the sch is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAbvPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAbvPf.lean#L12-L14

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_ea.hex_18.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAbvPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.sch_isPullback {P X Y Z : Scheme.{0}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) : IsPullback (sch.map fst) (sch.map snd) (sch.map f) (sch.map g) := by sorry
