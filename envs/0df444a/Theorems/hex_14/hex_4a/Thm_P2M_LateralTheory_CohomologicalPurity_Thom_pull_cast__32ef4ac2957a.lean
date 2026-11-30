-- Prove2me | Theorems.hex_14.hex_4a.Thm_P2M_LateralTheory_CohomologicalPurity_Thom_pull_cast__32ef4ac2957a
-- name    : P2M_LateralTheory_CohomologicalPurity_Thom_pull_cast__32ef4ac2957a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:19.521473+00:00
-- url     : https://prove2.me/theorems/144a73a2-23c7-57f8-97a8-c3524c29bef2
-- title:
--   P2 M Lateral Theory Cohomological Purity Thom pull cast  32ef4ac2957a: P2 M Lateral Theory Cohomological Purity Thom pull cast  32ef4ac2957a
-- statement:
--   The P2 M Lateral Theory Cohomological Purity Thom pull cast  32ef4ac2957a construction uses the P2 M Lateral Theory Cohomological Purity Thom pull cast  32ef4ac2957a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBPf.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPBPf.lean#L41-L43

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_4b.hex_c5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPBPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem P2M_LateralTheory_CohomologicalPurity_Thom_pull_cast__32ef4ac2957a {q : ℕ} {E E' : Spc} (f : E ⟶ E') {n i n' i' : ℤ} (hn : n = n') (hi : i = i')
    (x : Ht q E' n i) : pull _ f _ _ (Ht.cast hn hi x) = Ht.cast (E := E) hn hi (pull _ f _ _ x) := by sorry

alias «LateralTheory».«CohomologicalPurity».«Thom».«pull_cast'» := P2M_LateralTheory_CohomologicalPurity_Thom_pull_cast__32ef4ac2957a
