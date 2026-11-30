-- Prove2me | Theorems.hex_1d.hex_87.Thm_GlobalTheory_CompanionTheory_ToricBasis_symm_of_posSemidef
-- name    : GlobalTheory.CompanionTheory.ToricBasis.symm_of_posSemidef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:17:13.443098+00:00
-- url     : https://prove2.me/theorems/1d87a12f-c39a-4839-9f67-d3a1c4bb667a
-- title:
--   Toric Basis: symm of pos Semidef
-- statement:
--   The Toric Basis construction uses the symm of pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsAdaptedUnimodular.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsAdaptedUnimodular.lean#L99-L105

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ToricBasis

theorem GlobalTheory.CompanionTheory.ToricBasis.symm_of_posSemidef {g : ℕ} {A : Matrix (Fin g) (Fin g) ℤ}
    (hA : (A.map (fun x : ℤ => (x : ℝ))).PosSemidef) : Aᵀ = A := by sorry
