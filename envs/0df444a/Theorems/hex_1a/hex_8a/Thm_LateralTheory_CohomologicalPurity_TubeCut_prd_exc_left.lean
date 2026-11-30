-- Prove2me | Theorems.hex_1a.hex_8a.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_exc_left
-- name    : LateralTheory.CohomologicalPurity.TubeCut.prd_exc_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:35.781828+00:00
-- url     : https://prove2.me/theorems/1a8a4027-4036-5306-89ef-715b55131d1d
-- title:
--   Tube Cut: prd exc left
-- statement:
--   The Tube Cut construction uses the prd exc left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L98-L103

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_1f.hex_00.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdRingPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.prd_exc_left (q : ℕ) {P'' P' P : Arrow Spc} {φ : P'' ⟶ P'} {ψ : P' ⟶ P} (h : Exc q (φ ≫ ψ))
    (h' : Exc q ψ) : Exc q φ := by sorry
