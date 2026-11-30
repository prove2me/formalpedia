-- Prove2me | Theorems.hex_3b.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_kMinor_mul_div_mem
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.kMinor_mul_div_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:23.987511+00:00
-- url     : https://prove2.me/theorems/3b7eb86c-2c14-4f8d-b0fb-a8ffcb778e05
-- title:
--   Cell: k Minor mul div mem
-- statement:
--   The Cell construction uses the k Minor mul div mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsUnitOfSumEqOne.lean#L42-L48

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.kMinor_mul_div_mem {F : Type} [Field F] (D : Subring F) {n m r : ℕ} (A : Matrix (Fin n) (Fin m) F)
    (B : Matrix (Fin m) (Fin r) F) (k : ℕ) (hk : k ≤ r) (c : F) (hA : ∀ a b, A a b ∈ D)
    (hB : ∀ I, kMinor B k hk I / c ∈ D) (J : Fin k → Fin n) : kMinor (A * B) k hk J / c ∈ D := by sorry
