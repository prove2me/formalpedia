-- Prove2me | Theorems.hex_07.hex_b9.Thm_LateralTheory_CohomologicalPurity_TubeCut_quot_bij_of_eq
-- name    : LateralTheory.CohomologicalPurity.TubeCut.quot_bij_of_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:23.611015+00:00
-- url     : https://prove2.me/theorems/07b93218-68d2-5f10-ab9c-101e3b974ba6
-- title:
--   Tube Cut: quot bij of eq
-- statement:
--   The Tube Cut construction uses the quot bij of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocIsoPf.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocIsoPf.lean#L27-L30

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_e1.hex_b8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocIsoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.quot_bij_of_eq {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I J : Ideal A) (e : J = I) (K : Ideal B)
    (hK : K = I.map φ) (h : J ≤ K.comap φ) (hb : Function.Bijective (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map)) :
    Function.Bijective (Ideal.quotientMap K φ h) := by sorry
