-- Prove2me | Theorems.hex_0f.hex_3b.Thm_GlobalTheory_CompanionTheory_LevBd_row_bracket
-- name    : GlobalTheory.CompanionTheory.LevBd.row_bracket
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:16.699983+00:00
-- url     : https://prove2.me/theorems/0f3b62c8-4f1b-5db2-b43d-fa8a1f30e753
-- title:
--   Lev Bd: row bracket
-- statement:
--   The Lev Bd construction uses the row bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L326-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L326-L359

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevBd.row_bracket (lev : Fin n → ℕ) (s : Bool) {a b : Fin n} (h : Sx lev a b) (Y : Module.End ℂ (Cq n V)) :
    (∑ m : Lt n, ∑ k : Lt n, if inUU lev m ∧ b = m.2.1.1 ∧ k.1 = xor s m.1 ∧ k.2.1.1 = a ∧ k.2.1.2 = m.2.1.2 then
        creL k * annL m * Y else 0) = Wf (aE lev) (cE lev) s a b * Y := by sorry
