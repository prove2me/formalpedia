-- Prove2me | Theorems.hex_02.hex_52.Thm_GlobalTheory_Henselisation_EtNbhd_flat_B
-- name    : GlobalTheory.Henselisation.EtNbhd.flat_B
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:44:45.824922+00:00
-- url     : https://prove2.me/theorems/0252802b-cfb6-51b8-a037-d14960f08376
-- title:
--   Et Nbhd: flat B
-- statement:
--   The Et Nbhd construction uses the flat B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalRingPointedEtaleNeighbourhood.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatLocalRingPointedEtaleNeighbourhood.lean#L7-L10

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_9c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalRingPointedEtaleNeighbourhood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
open GlobalTheory GlobalTheory.Henselisation

theorem GlobalTheory.Henselisation.EtNbhd.flat_B : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R), Module.Flat R i.B := by sorry
