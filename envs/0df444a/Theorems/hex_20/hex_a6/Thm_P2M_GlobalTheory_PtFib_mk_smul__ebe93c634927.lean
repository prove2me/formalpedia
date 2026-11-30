-- Prove2me | Theorems.hex_20.hex_a6.Thm_P2M_GlobalTheory_PtFib_mk_smul__ebe93c634927
-- name    : P2M_GlobalTheory_PtFib_mk_smul__ebe93c634927
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:28:22.763878+00:00
-- url     : https://prove2.me/theorems/20a6e0f0-cdc8-434e-9719-21adf13efc27
-- title:
--   P2 M Global Theory Pt Fib mk smul  ebe93c634927: P2 M Global Theory Pt Fib mk smul  ebe93c634927
-- statement:
--   The P2 M Global Theory Pt Fib mk smul  ebe93c634927 construction uses the P2 M Global Theory Pt Fib mk smul  ebe93c634927 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLieBundleIntersection.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeLieBundleIntersection.lean#L25-L27

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
import Definitions.hex_de.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMass
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLieBundleIntersection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.PtFib
open MulAction GlobalTheory.MassConj
variable {H X : Type} [Group H] [MulAction H X]

theorem P2M_GlobalTheory_PtFib_mk_smul__ebe93c634927 {T α : Type} [Group T] [MulAction T α] (t : T) (x : α) :
    (Quotient.mk'' (t • x) : orbitRel.Quotient T α) = Quotient.mk'' x := by sorry

alias «GlobalTheory».«PtFib».«mk_smul'» := P2M_GlobalTheory_PtFib_mk_smul__ebe93c634927
