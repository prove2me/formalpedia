-- Prove2me | Theorems.hex_0f.hex_67.Thm_GlobalTheory_CompanionTheory_SuppBound_psd_sandwich
-- name    : GlobalTheory.CompanionTheory.SuppBound.psd_sandwich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:25:02.372369+00:00
-- url     : https://prove2.me/theorems/0f67860e-6d45-58e9-bf8a-13ca30a09080
-- title:
--   Supp Bound: psd sandwich
-- statement:
--   The Supp Bound construction uses the psd sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L82-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L82-L95

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SuppBound.psd_sandwich {N W : Matrix (Fin n) (Fin n) ℂ} {M : ℝ} (hM : fr N ≤ M) :
    (M • (W * Wᴴ) - (W * N) * (W * N)ᴴ).PosSemidef := by sorry
