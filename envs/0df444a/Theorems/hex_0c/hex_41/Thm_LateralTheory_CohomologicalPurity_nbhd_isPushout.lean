-- Prove2me | Theorems.hex_0c.hex_41.Thm_LateralTheory_CohomologicalPurity_nbhd_isPushout
-- name    : LateralTheory.CohomologicalPurity.nbhd_isPushout
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:50.044009+00:00
-- url     : https://prove2.me/theorems/0c41f3b4-58d7-51d8-ae80-fb755198ada3
-- title:
--   Cohomological Purity: nbhd is Pushout
-- statement:
--   The Cohomological Purity construction uses the nbhd is Pushout property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbhdExcPf.lean#L20-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbhdExcPf.lean#L20-L57

import Definitions.hex_0b.hex_2d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExcPf
import Definitions.hex_ef.hex_63.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbhdExcPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.nbhd_isPushout {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I : Ideal A) (hb : Function.Bijective
    (Ideal.quotientMap (I.map φ) φ Ideal.le_comap_map)) :
    IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (nbhdRet φ I hb)) (𝟙 (CommRingCat.of (A ⧸ I))) := by sorry
