-- Prove2me | Theorems.hex_02.hex_df.Thm_P2M_GlobalTheory_BRing_____58a2773948a5
-- name    : P2M_GlobalTheory_BRing_____58a2773948a5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:24.951453+00:00
-- url     : https://prove2.me/theorems/02df8435-82b7-5afd-9e7e-8123e3300f26
-- title:
--   P2 M Global Theory BRing     58a2773948a5: P2 M Global Theory BRing     58a2773948a5
-- statement:
--   The P2 M Global Theory BRing     58a2773948a5 construction uses the P2 M Global Theory BRing     58a2773948a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfEqZero.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvdOfEqZero.lean#L81-L82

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

theorem P2M_GlobalTheory_BRing_____58a2773948a5 {ε : PreTilt O p} (hε : IsPrimitiveSystem ε) : θ hε (τ ε) = 0 := by sorry

alias «GlobalTheory».«BRing».«θ_τ» := P2M_GlobalTheory_BRing_____58a2773948a5
