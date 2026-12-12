-- Prove2me | Theorems.hex_0a.hex_90.Thm_GlobalTheory_CompanionTheory_CapScal_capS_eq
-- name    : GlobalTheory.CompanionTheory.CapScal.capS_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:43:31.464694+00:00
-- url     : https://prove2.me/theorems/0a909121-2fdf-513f-8e8a-d17f2024be8e
-- title:
--   Cap Scal: cap S eq
-- statement:
--   The Cap Scal construction uses the cap S eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L627-L630
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarActionFifthReal.lean#L627-L630

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_75.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHeckeCapelliOperators
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_61.hex_ea.Thm_GlobalTheory_FiltrationEquivalenceRelation_blk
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
variable {H : Type} [AddCommGroup H] [Module ℂ H] {n : ℕ}

theorem GlobalTheory.CompanionTheory.CapScal.capS_eq {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (F : Fin n → Fin n → Module.End ℂ V) (lev : Fin n → ℕ)
    (j : ℕ) (u : ℂ) : capS F lev j u = Formalism.REAL.qdet (fun p q => F (blkE lev j p) (blkE lev j q))
      (u + (((blk lev j).card : ℂ) - 1) / 2) := by sorry
