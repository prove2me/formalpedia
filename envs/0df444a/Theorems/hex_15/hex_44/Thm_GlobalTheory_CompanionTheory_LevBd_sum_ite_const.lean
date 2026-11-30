-- Prove2me | Theorems.hex_15.hex_44.Thm_GlobalTheory_CompanionTheory_LevBd_sum_ite_const
-- name    : GlobalTheory.CompanionTheory.LevBd.sum_ite_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:46.357363+00:00
-- url     : https://prove2.me/theorems/15449f2a-3cc7-5db1-af18-0b5070c2d289
-- title:
--   Lev Bd: sum ite const
-- statement:
--   The Lev Bd construction uses the sum ite const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L24-L26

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
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.LevBd.sum_ite_const {κ M : Type*} [AddCommMonoid M] (s : Finset κ) (P : Prop) [Decidable P] (f : κ → M) :
    (∑ i ∈ s, if P then f i else 0) = if P then ∑ i ∈ s, f i else 0 := by sorry
