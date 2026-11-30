-- Prove2me | Theorems.hex_10.hex_63.Thm_GlobalTheory_CompanionTheory_LevBd_sum_k
-- name    : GlobalTheory.CompanionTheory.LevBd.sum_k
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:55:13.425246+00:00
-- url     : https://prove2.me/theorems/1063e907-10cc-5371-9234-4868a27e54d1
-- title:
--   Lev Bd: sum k
-- statement:
--   The Lev Bd construction uses the sum k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L215-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L215-L222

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

theorem GlobalTheory.CompanionTheory.LevBd.sum_k {M : Type*} [AddCommMonoid M] (u : Bool) {a c : Fin n} (h : a < c) (g : Lt n → M) :
    (∑ k : Lt n, if k.1 = u ∧ k.2.1 = (a, c) then g k else 0) = g (u, ⟨(a, c), h⟩) := by sorry
