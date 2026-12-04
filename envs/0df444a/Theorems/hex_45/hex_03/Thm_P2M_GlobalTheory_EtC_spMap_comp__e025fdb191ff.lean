-- Prove2me | Theorems.hex_45.hex_03.Thm_P2M_GlobalTheory_EtC_spMap_comp__e025fdb191ff
-- name    : P2M_GlobalTheory_EtC_spMap_comp__e025fdb191ff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:05:05.780658+00:00
-- url     : https://prove2.me/theorems/4503161a-4904-5b5f-90a1-54288168bb9d
-- title:
--   P2 M Global Theory Et C sp Map comp  e025fdb191ff: P2 M Global Theory Et C sp Map comp  e025fdb191ff
-- statement:
--   The P2 M Global Theory Et C sp Map comp  e025fdb191ff construction uses the P2 M Global Theory Et C sp Map comp  e025fdb191ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHomotopyInvariantTwistsOfFilteredColimit.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHomotopyInvariantTwistsOfFilteredColimit.lean#L131-L134

import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_ce.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuity
import Definitions.hex_8c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHomotopyInvariantTwistsOfFilteredColimit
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
noncomputable section
open GlobalTheory GlobalTheory.EtC

theorem P2M_GlobalTheory_EtC_spMap_comp__e025fdb191ff {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap (g.comp f) = spMap g ≫ spMap f := by sorry

alias «GlobalTheory».«EtC».«spMap_comp'» := P2M_GlobalTheory_EtC_spMap_comp__e025fdb191ff
