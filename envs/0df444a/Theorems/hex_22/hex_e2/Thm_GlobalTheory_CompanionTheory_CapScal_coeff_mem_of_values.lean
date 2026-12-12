-- Prove2me | Theorems.hex_22.hex_e2.Thm_GlobalTheory_CompanionTheory_CapScal_coeff_mem_of_values
-- name    : GlobalTheory.CompanionTheory.CapScal.coeff_mem_of_values
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:27:52.345344+00:00
-- url     : https://prove2.me/theorems/22e2be30-b0ea-5972-a6fc-532bde6b5ad4
-- title:
--   Cap Scal: coeff mem of values
-- statement:
--   The Cap Scal construction uses the coeff mem of values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L416-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L416-L423

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_16.hex_7f.Thm_GlobalTheory_CompanionTheory_CapCoeff_coeff_mem_of_values

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CapScal
open Polynomial

theorem GlobalTheory.CompanionTheory.CapScal.coeff_mem_of_values {A : Type} [AddCommGroup A] [Module ℂ A] (W : Submodule ℂ A) (N : ℕ) (c : ℕ → A)
    (h : ∀ u : ℂ, ∑ k ∈ range N, u ^ k • c k ∈ W) : ∀ k ∈ range N, c k ∈ W := by sorry
