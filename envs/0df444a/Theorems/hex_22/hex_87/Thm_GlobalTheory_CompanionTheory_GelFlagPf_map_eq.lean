-- Prove2me | Theorems.hex_22.hex_87.Thm_GlobalTheory_CompanionTheory_GelFlagPf_map_eq
-- name    : GlobalTheory.CompanionTheory.GelFlagPf.map_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:59:55.636157+00:00
-- url     : https://prove2.me/theorems/228787ef-9aba-53e9-a769-2f90669679d9
-- title:
--   Gel Flag Pf: map eq
-- statement:
--   The Gel Flag Pf construction uses the map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L106-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffMulRight.lean#L106-L137

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_30.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommuteStatement
import Definitions.hex_8b.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormalStatement
import Definitions.hex_8e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelFlagPf
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.GelFlagPf.map_eq {W : Submodule ℂ (Fin n → ℂ)} {blk : Fin n → ℕ} {k : ℕ} {P g : Mat n} (hP : IsUnit P) (hg : IsUnit g)
    (hW : ∀ v, v ∈ W ↔ ∀ a, k < blk a → (P⁻¹ *ᵥ v) a = 0) (hblk : ∀ a b, blk b < blk a → g a b = 0) :
    W.map (Matrix.mulVecLin (P * g * P⁻¹)) = W := by sorry
