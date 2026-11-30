-- Prove2me | Theorems.hex_04.hex_e1.Thm_GlobalTheory_T_etaleNbhdLocalRingToHenselisation_algebraMap
-- name    : GlobalTheory.T.etaleNbhdLocalRingToHenselisation_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:47:36.535277+00:00
-- url     : https://prove2.me/theorems/04e1e2ad-ce12-596f-adbf-86b402cff7cb
-- title:
--   T: etale Nbhd Local Ring To Henselisation algebra Map
-- statement:
--   The T construction uses the etale Nbhd Local Ring To Henselisation algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingToHenselisationAlgebraMapStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingToHenselisationAlgebraMapStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationAlgebraMap
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationAlgebraMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleNbhdLocalRingToHenselisation_algebraMap : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R) (r : R), Hens.of i (algebraMap R i.B r) = algebraMap R (Hens R) r := by sorry
