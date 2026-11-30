-- Prove2me | Theorems.hex_26.hex_f8.Thm_GlobalTheory_CompanionTheory_CommAlg_SatOfInj_mem_max_smul_top_iff
-- name    : GlobalTheory.CompanionTheory.CommAlg.SatOfInj.mem_max_smul_top_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:18:49.214228+00:00
-- url     : https://prove2.me/theorems/26f80ee9-afe2-4e8f-9e38-419a63e2c465
-- title:
--   Sat Of Inj: mem max smul top iff
-- statement:
--   The Sat Of Inj construction uses the mem max smul top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemMaxSmulTopIff.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemMaxSmulTopIff.lean#L8-L17

import Mathlib
import Definitions.hex_b4.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemMaxSmulTopIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg GlobalTheory.CompanionTheory.CommAlg.SatOfInj

theorem GlobalTheory.CompanionTheory.CommAlg.SatOfInj.mem_max_smul_top_iff {R M : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup M] [Module R M] {π : R} (hπ : Irreducible π) (x : M) :
    x ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) ↔ ∃ z : M, x = π • z := by sorry
