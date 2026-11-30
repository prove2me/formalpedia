-- Prove2me | Theorems.hex_2a.hex_e7.Thm_LateralTheory_E_LeafLinePf_pull_cast
-- name    : LateralTheory.E.LeafLinePf.pull_cast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:46:15.816478+00:00
-- url     : https://prove2.me/theorems/2ae7b5ab-576f-5691-b1e4-afa2892471a9
-- title:
--   Leaf Line Pf: pull cast
-- statement:
--   The Leaf Line Pf construction uses the pull cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLinePf.lean#L76-L78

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

theorem LateralTheory.E.LeafLinePf.pull_cast {q : ℕ} {E E' : Spc} (f : E ⟶ E') {n i n' i' : ℤ} (hn : n = n') (hi : i = i') (x : Ht q E' n i) :
    pull _ f _ _ (x.cast hn hi) = Ht.cast (q := q) (E := E) hn hi (pull _ f _ _ x) := by sorry
