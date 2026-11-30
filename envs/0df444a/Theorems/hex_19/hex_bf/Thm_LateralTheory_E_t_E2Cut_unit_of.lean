-- Prove2me | Theorems.hex_19.hex_bf.Thm_LateralTheory_E_t_E2Cut_unit_of
-- name    : LateralTheory.E.t_E2Cut.unit_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:52.383607+00:00
-- url     : https://prove2.me/theorems/19bfa5b3-ae95-514e-83c4-4d7c59e8923c
-- title:
--   t E2 Cut: unit of
-- statement:
--   The t E2 Cut construction uses the unit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L171-L173

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut

theorem LateralTheory.E.t_E2Cut.unit_of {q : ℕ} {A : Type} [CommRing A] (h : IsUnit (q : A)) {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) :
    IsUnit (q : Γ(X, ⊤)) := by sorry
