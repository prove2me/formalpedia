-- Prove2me | Theorems.hex_45.hex_6c.Thm_LateralTheory_CohomologicalPurity_TubeCut_prd_pull_bij
-- name    : LateralTheory.CohomologicalPurity.TubeCut.prd_pull_bij
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:35.823454+00:00
-- url     : https://prove2.me/theorems/456c8d72-be91-55df-bae9-f3772b692716
-- title:
--   Tube Cut: prd pull bij
-- statement:
--   The Tube Cut construction uses the prd pull bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L110-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdRingPf.lean#L110-L126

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

theorem LateralTheory.CohomologicalPurity.TubeCut.prd_pull_bij {R S : Type} [CommRing R] [CommRing S] (g : R →+* S) (hg : Function.Bijective g) (q : ℕ)
    (i n : ℤ) : Function.Bijective (pull _ (spMap g) (tw q i) n) := by sorry
