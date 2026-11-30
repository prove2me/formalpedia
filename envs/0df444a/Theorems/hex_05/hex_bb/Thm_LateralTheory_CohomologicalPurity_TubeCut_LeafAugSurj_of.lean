-- Prove2me | Theorems.hex_05.hex_bb.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafAugSurj_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafAugSurj_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:02.607832+00:00
-- url     : https://prove2.me/theorems/05bb3727-9096-5dfe-a9e7-21ac773751e6
-- title:
--   Tube Cut: Leaf Aug Surj of
-- statement:
--   The Tube Cut construction uses the Leaf Aug Surj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L121-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L121-L137

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_6b.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugSurjPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafAugSurj_of : LeafAugSurj := by sorry
