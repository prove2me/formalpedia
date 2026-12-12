-- Prove2me | Theorems.hex_06.hex_50.Thm_GlobalTheory_CompanionTheory_CapScal_capComm
-- name    : GlobalTheory.CompanionTheory.CapScal.capComm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:42:45.397483+00:00
-- url     : https://prove2.me/theorems/0650065c-97fc-5967-a5ce-98bb5fbfa7ba
-- title:
--   Cap Scal: cap Comm
-- statement:
--   The Cap Scal construction uses the cap Comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L639-L668
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L639-L668

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev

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
variable {H : Type} [AddCommGroup H] [Module ℂ H] {n : ℕ}

theorem GlobalTheory.CompanionTheory.CapScal.capComm : ∀ (n : ℕ) (lev : Fin n → ℕ) (H : Type) [AddCommGroup H] [Module ℂ H]
    (F1 F2 : Fin n → Fin n → Module.End ℂ H), IsLevPairA lev F1 F2 → ∀ (j j' : ℕ) (u v : ℂ),
    Commute (capS F1 lev j u) (capS F1 lev j' v) ∧ Commute (capS F2 lev j u) (capS F2 lev j' v) ∧
      Commute (capS F1 lev j u) (capS F2 lev j' v) := by sorry
