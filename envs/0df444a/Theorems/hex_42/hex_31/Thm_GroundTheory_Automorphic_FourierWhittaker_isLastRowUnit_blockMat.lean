-- Prove2me | Theorems.hex_42.hex_31.Thm_GroundTheory_Automorphic_FourierWhittaker_isLastRowUnit_blockMat
-- name    : GroundTheory.Automorphic.FourierWhittaker.isLastRowUnit_blockMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:41.199747+00:00
-- url     : https://prove2.me/theorems/423153ef-9280-5743-80fb-a659af3e7798
-- title:
--   Fourier Whittaker: is Last Row Unit block Mat
-- statement:
--   The Fourier Whittaker construction uses the is Last Row Unit block Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L128-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L128-L133

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.isLastRowUnit_blockMat {j : ℕ} (h : Matrix (Fin j) (Fin j) K) :
    IsLastRowUnit (blockMat (n := j + 1) (Nat.le_succ j) h) := by sorry
