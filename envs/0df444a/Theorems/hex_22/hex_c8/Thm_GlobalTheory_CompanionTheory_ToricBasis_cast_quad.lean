-- Prove2me | Theorems.hex_22.hex_c8.Thm_GlobalTheory_CompanionTheory_ToricBasis_cast_quad
-- name    : GlobalTheory.CompanionTheory.ToricBasis.cast_quad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:17:08.672905+00:00
-- url     : https://prove2.me/theorems/22c8e1f4-9776-425f-b7ed-c08a7ec06145
-- title:
--   Toric Basis: cast quad
-- statement:
--   The Toric Basis construction uses the cast quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsAdaptedUnimodular.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsAdaptedUnimodular.lean#L75-L79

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

theorem GlobalTheory.CompanionTheory.ToricBasis.cast_quad {g : ℕ} (A : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) :
    star (fun i => (v i : ℝ)) ⬝ᵥ (A.map (fun x : ℤ => (x : ℝ))) *ᵥ (fun i => (v i : ℝ))
      = ((v ⬝ᵥ A *ᵥ v : ℤ) : ℝ) := by sorry
