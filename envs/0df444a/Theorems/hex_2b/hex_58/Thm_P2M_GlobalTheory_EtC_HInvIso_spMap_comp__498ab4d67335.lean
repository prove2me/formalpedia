-- Prove2me | Theorems.hex_2b.hex_58.Thm_P2M_GlobalTheory_EtC_HInvIso_spMap_comp__498ab4d67335
-- name    : P2M_GlobalTheory_EtC_HInvIso_spMap_comp__498ab4d67335
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:50.037385+00:00
-- url     : https://prove2.me/theorems/2b58b831-5dd2-580c-a959-03ef3cb2acd6
-- title:
--   P2 M Global Theory Et C HInv Iso sp Map comp  498ab4d67335: P2 M Global Theory Et C HInv Iso sp Map comp  498ab4d67335
-- statement:
--   The P2 M Global Theory Et C HInv Iso sp Map comp  498ab4d67335 construction uses the P2 M Global Theory Et C HInv Iso sp Map comp  498ab4d67335 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHomotopyInvariantTwistsOfRingEquiv.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHomotopyInvariantTwistsOfRingEquiv.lean#L9-L11

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_07.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.HInvIso

theorem P2M_GlobalTheory_EtC_HInvIso_spMap_comp__498ab4d67335 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap (g.comp f) = spMap g ≫ spMap f := by sorry

alias «GlobalTheory».«EtC».«HInvIso».«spMap_comp'» := P2M_GlobalTheory_EtC_HInvIso_spMap_comp__498ab4d67335
