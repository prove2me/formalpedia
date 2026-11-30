-- Prove2me | Theorems.hex_39.hex_17.Thm_GroundTheory_Automorphic_FourierWhittaker_stepCoeff_diagonal_blockGL
-- name    : GroundTheory.Automorphic.FourierWhittaker.stepCoeff_diagonal_blockGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:37:37.747938+00:00
-- url     : https://prove2.me/theorems/39179a56-26b7-55ac-9d78-c71cf33dec1d
-- title:
--   Fourier Whittaker: step Coeff diagonal block GL
-- statement:
--   The Fourier Whittaker construction uses the step Coeff diagonal block GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L166-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/PartialCoeffDiagonalBlockGLEqVecCoeff.lean#L166-L199

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul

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

theorem GroundTheory.Automorphic.FourierWhittaker.stepCoeff_diagonal_blockGL {j : ℕ} (hj : j < n) (h : GL (Fin j) K)
    {F : AdelicGLn.AdelicGL K n → ℂ}
    (hB : ∀ g, F (AdelicGLn.diagonal K n (blockGL hj.le h) * g) = F g)
    (hC : ∀ (ξ : Fin j → K) g, F (AdelicGLn.diagonal K n (colGL j ξ) * g) = F g)
    (g : AdelicGLn.AdelicGL K n) :
    stepCoeff j F (AdelicGLn.diagonal K n (blockGL hj.le h) * g) =
      vecCoeff (fun y => F (colGL j y * g)) (Matrix.vecMul (lastVec j) (h : Matrix (Fin j) (Fin j) K)) := by sorry
