-- Prove2me | Theorems.hex_2d.hex_22.Thm_LateralTheory_EtaleFoundations_etale_twisted_cup_assoc_of_twisted_pairing_exists_assoc
-- name    : LateralTheory.EtaleFoundations.etale_twisted_cup_assoc_of_twisted_pairing_exists_assoc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:56.574808+00:00
-- url     : https://prove2.me/theorems/2d226815-f0a7-51a8-9bf9-8a26fd4d0da6
-- title:
--   Etale Foundations: etale twisted cup assoc of twisted pairing exists assoc
-- statement:
--   The Etale Foundations construction uses the etale twisted cup assoc of twisted pairing exists assoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTwistedCupAssocOfTwistedPairingExistsAssoc.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTwistedCupAssocOfTwistedPairingExistsAssoc.lean#L34-L43

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_a9.hex_32.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupProductAssociative
import Definitions.hex_f0.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupAssocOfTwistedPairingExistsAssoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_twisted_cup_assoc_of_twisted_pairing_exists_assoc (hex : t_twpair_ex) (has : t_pair_assoc) : EtaleTwistedCupProductAssociative := by sorry
