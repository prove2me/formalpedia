-- Prove2me | Theorems.hex_26.hex_3f.Thm_GlobalTheory_CompanionTheory_LevChainRel_ite_zero_eq
-- name    : GlobalTheory.CompanionTheory.LevChainRel.ite_zero_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:11.358704+00:00
-- url     : https://prove2.me/theorems/263fc7e0-b304-5ec5-b3b1-d4a4332bfb39
-- title:
--   Lev Chain Rel: ite zero eq
-- statement:
--   The Lev Chain Rel construction uses the ite zero eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L176-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L176-L177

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

theorem GlobalTheory.CompanionTheory.LevChainRel.ite_zero_eq (P : Prop) [Decidable P] (X : ℂ) : (if P then X else 0) = (if P then 1 else 0) * X := by sorry
