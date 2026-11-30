-- Prove2me | Theorems.hex_38.hex_80.Thm_LateralTheory_CohomologicalPurity_NbPf_isPushout_psi
-- name    : LateralTheory.CohomologicalPurity.NbPf.isPushout_psi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:40.745005+00:00
-- url     : https://prove2.me/theorems/388052e0-2935-54c5-a151-7a6decc64aba
-- title:
--   Nb Pf: is Pushout psi
-- statement:
--   The Nb Pf construction uses the is Pushout psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbPf.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbPf.lean#L20-L46

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_c2.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.NbPf
variable {A B : Type} [CommRing A] [CommRing B]

theorem LateralTheory.CohomologicalPurity.NbPf.isPushout_psi (φ : A →+* B) (I : Ideal A) (hb) :
    IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (psi φ I hb)) (𝟙 (CommRingCat.of (A ⧸ I))) := by sorry
