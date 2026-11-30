-- Prove2me | Theorems.hex_01.hex_2a.Thm_LateralTheory_CohomologicalPurity_Thom_pull_hyp
-- name    : LateralTheory.CohomologicalPurity.Thom.pull_hyp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:16.878396+00:00
-- url     : https://prove2.me/theorems/012ad8d2-ad1f-57a3-b177-75da4bf05703
-- title:
--   Thom: pull hyp
-- statement:
--   The Thom construction uses the pull hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauUPf.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauUPf.lean#L23-L26

import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
import Definitions.hex_56.hex_68.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauUPf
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

theorem LateralTheory.CohomologicalPurity.Thom.pull_hyp (h6 : DivisorNaturality) (q : ℕ) [NeZero q] (d : ℕ) (R : Type) [CommRing R] (hI : Inv q (PR d 0 R)) :
    pull _ (prod.map (Pj.tail d) (𝟙 _) : PR (d + 1) 1 R ⟶ PR d 0 R) _ _ (hyp q d 0 R) = hyp q (d + 1) 1 R := by sorry
