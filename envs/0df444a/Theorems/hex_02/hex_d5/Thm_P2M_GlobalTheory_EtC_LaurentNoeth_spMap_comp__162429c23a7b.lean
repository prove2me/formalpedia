-- Prove2me | Theorems.hex_02.hex_d5.Thm_P2M_GlobalTheory_EtC_LaurentNoeth_spMap_comp__162429c23a7b
-- name    : P2M_GlobalTheory_EtC_LaurentNoeth_spMap_comp__162429c23a7b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:05:10.254862+00:00
-- url     : https://prove2.me/theorems/02d5a18f-a29b-5c2b-85ac-3e60faf608c4
-- title:
--   P2 M Global Theory Et C Laurent Noeth sp Map comp  162429c23a7b: P2 M Global Theory Et C Laurent Noeth sp Map comp  162429c23a7b
-- statement:
--   The P2 M Global Theory Et C Laurent Noeth sp Map comp  162429c23a7b construction uses the P2 M Global Theory Et C Laurent Noeth sp Map comp  162429c23a7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCohomologyVanishingOfNoetherianHenselian.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentCohomologyVanishingOfNoetherianHenselian.lean#L53-L56

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_bc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianShFactorStatement
import Definitions.hex_81.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentCohomologyVanishingOfNoetherianHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.LaurentNoeth

theorem P2M_GlobalTheory_EtC_LaurentNoeth_spMap_comp__162429c23a7b {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (F : R →+* S) (G : S →+* T) :
    spMap (G.comp F) = spMap G ≫ spMap F := by sorry

alias «GlobalTheory».«EtC».«LaurentNoeth».«spMap_comp'» := P2M_GlobalTheory_EtC_LaurentNoeth_spMap_comp__162429c23a7b
