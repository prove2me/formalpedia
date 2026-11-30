-- Prove2me | Theorems.hex_2c.hex_9f.Thm_GlobalTheory_CompanionTheory_LevChainRel_leviFamilyTwo_eq_half_diff
-- name    : GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:14.215599+00:00
-- url     : https://prove2.me/theorems/2c9f2c5e-f90f-54a2-b75e-c26f92b83ef5
-- title:
--   Lev Chain Rel: levi Family Two eq half diff
-- statement:
--   The Lev Chain Rel construction uses the levi Family Two eq half diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L370-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L370-L374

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.leviFamilyTwo_eq_half_diff {lev : Fin n → ℕ} (E1 E2 : Fin n → Fin n → Module.End ℂ V) {p q : Fin n} (h : lev p = lev q) :
    secondLeviFamily lev E1 E2 p q = (1 / 2 : ℂ) • (Tc lev E1 E2 false p q - Tc lev E1 E2 true p q) := by sorry
