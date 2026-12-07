-- Prove2me | Theorems.hex_1e.hex_ef.Thm_GlobalTheory_CompanionTheory_SiegelConj_diag_single
-- name    : GlobalTheory.CompanionTheory.SiegelConj.diag_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:27:02.802483+00:00
-- url     : https://prove2.me/theorems/1eef162e-d54d-5527-8793-8405b2f6585b
-- title:
--   Siegel Conj: diag single
-- statement:
--   The Siegel Conj construction uses the diag single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SingleMulSingle.lean#L55-L59

import Mathlib
import Definitions.hex_f8.hex_9b.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelPar
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SingleMulSingle
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelConj
variable {R : Type} [CommRing R] {n r : ℕ}

theorem GlobalTheory.CompanionTheory.SiegelConj.diag_single (d : Fin r → R) (i : Fin r) :
    diagonal d * Matrix.single i i (1 : R) = d i • Matrix.single i i (1 : R) := by sorry
