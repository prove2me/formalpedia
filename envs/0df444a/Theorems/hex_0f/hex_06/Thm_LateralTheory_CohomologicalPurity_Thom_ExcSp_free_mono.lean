-- Prove2me | Theorems.hex_0f.hex_06.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_free_mono
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.free_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:01:23.489829+00:00
-- url     : https://prove2.me/theorems/0f06678f-94bf-5abe-ba8f-fb276629861c
-- title:
--   Exc Sp: free mono
-- statement:
--   The Exc Sp construction uses the free mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfMono.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPfMono.lean#L8-L20

import Definitions.hex_45.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfCone
import Definitions.hex_67.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.free_mono (R : Type) [CommRing R] {A B : PSh} (g : A ⟶ B) [Mono g] : Mono ((free R).map g) := by sorry
