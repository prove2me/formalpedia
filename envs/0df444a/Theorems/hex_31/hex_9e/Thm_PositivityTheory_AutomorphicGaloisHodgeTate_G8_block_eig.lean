-- Prove2me | Theorems.hex_31.hex_9e.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_block_eig
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.block_eig
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:40.654423+00:00
-- url     : https://prove2.me/theorems/319e9d96-f334-51e4-bb6d-49598c41ecd0
-- title:
--   G8: block eig
-- statement:
--   The G8 construction uses the block eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CoordsOfCommonEigenvector.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/CubeCechEquivalences/CoordsOfCommonEigenvector.lean#L36-L54

import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
import Definitions.hex_32.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CoordsOfCommonEigenvector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix TensorProduct
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.block_eig {k o : Type*} [Field k] [Fintype o] [DecidableEq o] {e : o → Type*} [∀ r, Fintype (e r)] [∀ r, DecidableEq (e r)]
    (M : ∀ r, Matrix (e r) (e r) k) (r₀ : o) (y : e r₀ → k) (t : k) (h : M r₀ *ᵥ y = t • y) :
    ∃ Y : (Σ r, e r) → k, (∀ i, Y ⟨r₀, i⟩ = y i) ∧ (∀ p, Y p ≠ 0 → p.1 = r₀) ∧
      ∀ (M' : ∀ r, Matrix (e r) (e r) k) (t' : k), M' r₀ *ᵥ y = t' • y →
        (blockDiagonal' M' - t' • (1 : Matrix (Σ r, e r) (Σ r, e r) k)) ^ 1 *ᵥ Y = 0 := by sorry
