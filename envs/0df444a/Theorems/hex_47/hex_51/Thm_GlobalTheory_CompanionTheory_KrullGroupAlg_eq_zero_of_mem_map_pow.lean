-- Prove2me | Theorems.hex_47.hex_51.Thm_GlobalTheory_CompanionTheory_KrullGroupAlg_eq_zero_of_mem_map_pow
-- name    : GlobalTheory.CompanionTheory.KrullGroupAlg.eq_zero_of_mem_map_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:51:05.78817+00:00
-- url     : https://prove2.me/theorems/47514820-6baa-5252-b639-074b0159ce4b
-- title:
--   Krull Group Alg: eq zero of mem map pow
-- statement:
--   The Krull Group Alg construction uses the eq zero of mem map pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EqZeroOfMemMapPow.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EqZeroOfMemMapPow.lean#L33-L41

import Mathlib
import Definitions.hex_f8.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EqZeroOfMemMapPow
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KrullGroupAlg

theorem GlobalTheory.CompanionTheory.KrullGroupAlg.eq_zero_of_mem_map_pow : ∀ (R M : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [AddCommGroup M] (x : AddMonoidAlgebra R M), (∀ n : ℕ, x ∈ Ideal.map (algebraMap R (AddMonoidAlgebra R M)) (IsLocalRing.maximalIdeal R ^ n)) → x = 0 := by sorry
