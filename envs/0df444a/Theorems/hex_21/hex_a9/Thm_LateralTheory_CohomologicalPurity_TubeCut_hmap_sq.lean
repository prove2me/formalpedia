-- Prove2me | Theorems.hex_21.hex_a9.Thm_LateralTheory_CohomologicalPurity_TubeCut_hmap_sq
-- name    : LateralTheory.CohomologicalPurity.TubeCut.hmap_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:59.791379+00:00
-- url     : https://prove2.me/theorems/21a9810c-a36d-563f-bd1e-319cbb21b458
-- title:
--   Tube Cut: hmap sq
-- statement:
--   The Tube Cut construction uses the hmap sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRefinePf.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRefinePf.lean#L12-L17

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_b4.hex_1b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRefinePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {d : ℕ}

theorem LateralTheory.CohomologicalPurity.TubeCut.hmap_sq (H : Hens) {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {I : Ideal A} {J : Ideal B} {K : Ideal C} {L : Ideal D} (a : A →+* B) (b : B →+* D) (c : A →+* C) (e : C →+* D)
    (ha : I ≤ J.comap a) (hb : J ≤ L.comap b) (hc : I ≤ K.comap c) (he : K ≤ L.comap e) (e0 : b.comp a = e.comp c) :
    (H.map b hb).comp (H.map a ha) = (H.map e he).comp (H.map c hc) := by sorry
