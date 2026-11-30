-- Prove2me | Theorems.hex_2a.hex_a3.Thm_GlobalTheory_CompanionTheory_SuppBound_trace_conj_unitary
-- name    : GlobalTheory.CompanionTheory.SuppBound.trace_conj_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:24:39.554231+00:00
-- url     : https://prove2.me/theorems/2aa3e52a-44e4-5051-8f9a-658f34099f5f
-- title:
--   Supp Bound: trace conj unitary
-- statement:
--   The Supp Bound construction uses the trace conj unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L304-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L304-L310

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

theorem GlobalTheory.CompanionTheory.SuppBound.trace_conj_unitary {d : Matrix (Fin n) (Fin n) ℂ} (hd : dᴴ * d = 1) (u : Matrix (Fin n) (Fin n) ℂ) :
    ((d * u) * (d * u)ᴴ).trace = (fr u : ℂ) := by sorry
