-- Prove2me | Theorems.hex_3f.hex_7c.Thm_P2M_GlobalTheory_BRing___a_2287974b7f58
-- name    : P2M_GlobalTheory_BRing___a_2287974b7f58
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T23:11:11.950474+00:00
-- url     : https://prove2.me/theorems/3f7ce718-17a2-5c35-84bd-bc1625dbb91b
-- title:
--   P2 M Global Theory BRing   a 2287974b7f58: P2 M Global Theory BRing   a 2287974b7f58
-- statement:
--   The P2 M Global Theory BRing   a 2287974b7f58 construction uses the P2 M Global Theory BRing   a 2287974b7f58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfEqZero.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfEqZero.lean#L98-L99

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_c1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdOfDvdIterates
import Definitions.hex_e3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Polynomial WittVector GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory GlobalTheory.BRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
variable (ε : PreTilt O p)

theorem P2M_GlobalTheory_BRing___a_2287974b7f58 (x : Ainf p O) : σ ε (a ε x) = a ε (frobenius x) := by sorry

alias «GlobalTheory».«BRing».«σ_a» := P2M_GlobalTheory_BRing___a_2287974b7f58
