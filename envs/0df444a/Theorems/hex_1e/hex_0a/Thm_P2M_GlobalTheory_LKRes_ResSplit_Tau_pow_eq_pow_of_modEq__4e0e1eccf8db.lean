-- Prove2me | Theorems.hex_1e.hex_0a.Thm_P2M_GlobalTheory_LKRes_ResSplit_Tau_pow_eq_pow_of_modEq__4e0e1eccf8db
-- name    : P2M_GlobalTheory_LKRes_ResSplit_Tau_pow_eq_pow_of_modEq__4e0e1eccf8db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:51:03.010874+00:00
-- url     : https://prove2.me/theorems/1e0ae90f-6b19-55c8-ab65-6a16480aaf1b
-- title:
--   P2 M Global Theory LKRes Res Split Tau pow eq pow of mod Eq  4e0e1eccf8db: P2 M Global Theory LKRes Res Split Tau pow eq pow of mod Eq  4e0e1eccf8db
-- statement:
--   The P2 M Global Theory LKRes Res Split Tau pow eq pow of mod Eq  4e0e1eccf8db construction uses the P2 M Global Theory LKRes Res Split Tau pow eq pow of mod Eq  4e0e1eccf8db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusAutomorphismGcd.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusAutomorphismGcd.lean#L10-L14

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_c8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusAutomorphismGcd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit GlobalTheory.LKRes.ResSplit.Tau

theorem P2M_GlobalTheory_LKRes_ResSplit_Tau_pow_eq_pow_of_modEq__4e0e1eccf8db {M : Type*} [Monoid M] {ζ : M} {N a b : ℕ} (hζ : ζ ^ N = 1)
    (h : a ≡ b [MOD N]) : ζ ^ a = ζ ^ b := by sorry

alias «GlobalTheory».«LKRes».«ResSplit».«Tau».«pow_eq_pow_of_modEq'» := P2M_GlobalTheory_LKRes_ResSplit_Tau_pow_eq_pow_of_modEq__4e0e1eccf8db
