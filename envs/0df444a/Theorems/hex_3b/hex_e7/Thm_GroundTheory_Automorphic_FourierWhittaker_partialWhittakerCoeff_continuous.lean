-- Prove2me | Theorems.hex_3b.hex_e7.Thm_GroundTheory_Automorphic_FourierWhittaker_partialWhittakerCoeff_continuous
-- name    : GroundTheory.Automorphic.FourierWhittaker.partialWhittakerCoeff_continuous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:41:02.491303+00:00
-- url     : https://prove2.me/theorems/3be7c133-ea6d-5fb7-8d92-b94bb397c715
-- title:
--   Fourier Whittaker: partial Whittaker Coeff continuous
-- statement:
--   The Fourier Whittaker construction uses the partial Whittaker Coeff continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L163-L167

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

theorem GroundTheory.Automorphic.FourierWhittaker.partialWhittakerCoeff_continuous {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : Continuous ϕ) (m : ℕ) :
    Continuous (partialWhittakerCoeff ϕ m) := by sorry
