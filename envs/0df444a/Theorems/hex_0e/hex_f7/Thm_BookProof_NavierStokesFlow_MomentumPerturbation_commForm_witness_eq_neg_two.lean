-- Prove2me | Theorems.hex_0e.hex_f7.Thm_BookProof_NavierStokesFlow_MomentumPerturbation_commForm_witness_eq_neg_two
-- name    : BookProof.NavierStokesFlow.MomentumPerturbation.commForm_witness_eq_neg_two
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-11T19:22:36.6749+00:00
-- url     : https://prove2.me/theorems/0ef7ac4a-cd1e-4f51-a6f6-53ed12e0f6b2
-- title:
--   `BookProof.NavierStokesFlow.MomentumPerturbation.commForm_witness_eq_neg_two` : commForm (pertHam linSymbol (eState 0) (eState 1)) (diagMax linSymbol) ⟨testState, testState_mem_max
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNavierStokesMomentumPerturbation`.
--
--   `BookProof.NavierStokesFlow.MomentumPerturbation.commForm_witness_eq_neg_two` : commForm (pertHam linSymbol (eState 0) (eState 1)) (diagMax linSymbol) ⟨testState, testState_mem_maxDom⟩ = -2
--
--   Formalization note: Lean 4 identifier `BookProof.NavierStokesFlow.MomentumPerturbation.commForm_witness_eq_neg_two`.

-- Generated from ChapterNavierStokesMomentumPerturbation.lean — theorem BookProof.NavierStokesFlow.MomentumPerturbation.commForm_witness_eq_neg_two
import Mathlib
import Definitions.hex_39.hex_68.Def_ChapterNavierStokesMomentumPerturbation
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_65.hex_6c.Def_ChapterNavierStokesFockManyMode
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Theorems.hex_d0.hex_45.Thm_BookProof_NavierStokesFlow_MomentumPerturbation_testState_mem_maxDom
open BookProof.NavierStokesFlow.FockManyMode
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.MomentumPerturbation




open LpNat BookProof.FarisLavine IkebeKato

variable {ι : Type*}

theorem BookProof.NavierStokesFlow.MomentumPerturbation.commForm_witness_eq_neg_two :
    commForm (pertHam linSymbol (eState 0) (eState 1)) (diagMax linSymbol)
      ⟨testState, testState_mem_maxDom⟩ = -2 := by sorry
