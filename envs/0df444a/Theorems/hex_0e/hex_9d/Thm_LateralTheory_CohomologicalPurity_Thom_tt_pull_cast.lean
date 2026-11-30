-- Prove2me | Theorems.hex_0e.hex_9d.Thm_LateralTheory_CohomologicalPurity_Thom_tt_pull_cast
-- name    : LateralTheory.CohomologicalPurity.Thom.tt_pull_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:20.897647+00:00
-- url     : https://prove2.me/theorems/0e9d026f-c226-5bc1-be07-9aaa701921f8
-- title:
--   Thom: tt pull cast
-- statement:
--   The Thom construction uses the tt pull cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauTopPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauTopPf.lean#L12-L14

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_eb.hex_74.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauTopPf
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

theorem LateralTheory.CohomologicalPurity.Thom.tt_pull_cast {q : ℕ} {E E' : Spc} (f : E ⟶ E') {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i')
    (a : Ht q E' n i) : pull _ f _ _ (Ht.cast h1 h2 a) = Ht.cast h1 h2 (pull _ f _ _ a) := by sorry
