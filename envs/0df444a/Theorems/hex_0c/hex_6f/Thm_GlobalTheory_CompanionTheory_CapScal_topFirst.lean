-- Prove2me | Theorems.hex_0c.hex_6f.Thm_GlobalTheory_CompanionTheory_CapScal_topFirst
-- name    : GlobalTheory.CompanionTheory.CapScal.topFirst
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:44:10.502484+00:00
-- url     : https://prove2.me/theorems/0c6f46e0-6e98-5bda-a0f8-cee8abadf566
-- title:
--   Cap Scal: top First
-- statement:
--   The Cap Scal construction uses the top First property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L108-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L108-L147

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem GlobalTheory.CompanionTheory.CapScal.topFirst : ∀ (n : ℕ) (L : Fin n → ℝ), StrictAnti L → ∀ lev π π' : Fin n → ℕ, Monotone lev →
    (∀ j, (univ.filter fun a => π a = j).card = (univ.filter fun a => lev a = j).card) →
    (∀ j, (univ.filter fun a => π' a = j).card = (univ.filter fun a => lev a = j).card) →
    (∀ j, ∑ a ∈ univ.filter (fun a => π a = j), L a + ∑ a ∈ univ.filter (fun a => π' a = j), L a =
      2 * ∑ a ∈ univ.filter (fun a => lev a = j), L a) → π = lev ∧ π' = lev := by sorry
