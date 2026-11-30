-- Prove2me | Theorems.hex_1f.hex_13.Thm_GroundTheory_Automorphic_FourierWhittaker_exp_smul_of_mul_self_eq_zero
-- name    : GroundTheory.Automorphic.FourierWhittaker.exp_smul_of_mul_self_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:41:06.968541+00:00
-- url     : https://prove2.me/theorems/1f131111-16b7-5202-8edc-4f412b2939d8
-- title:
--   Fourier Whittaker: exp smul of mul self eq zero
-- statement:
--   The Fourier Whittaker construction uses the exp smul of mul self eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L180-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L180-L189

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.exp_smul_of_mul_self_eq_zero {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {E : 𝔸} (hE : E * E = 0) (s : ℝ) :
    NormedSpace.exp (s • E) = 1 + s • E := by sorry
