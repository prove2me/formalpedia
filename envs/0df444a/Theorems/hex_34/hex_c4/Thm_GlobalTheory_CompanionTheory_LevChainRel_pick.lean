-- Prove2me | Theorems.hex_34.hex_c4.Thm_GlobalTheory_CompanionTheory_LevChainRel_pick
-- name    : GlobalTheory.CompanionTheory.LevChainRel.pick
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:22.963411+00:00
-- url     : https://prove2.me/theorems/34c43b14-becb-57bf-8da9-126d34e83c5e
-- title:
--   Lev Chain Rel: pick
-- statement:
--   The Lev Chain Rel construction uses the pick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L106-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L106-L115

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.pick (σ : Bool) (x y : Fin n) (h : x < y) (G : Bool → Fin n → Fin n → ℂ) :
    ∑ j : Lt n, (if j.1 = σ ∧ j.2.1 = (x, y) then (1 : ℂ) else 0) * G j.1 j.2.1.1 j.2.1.2 = G σ x y := by sorry
