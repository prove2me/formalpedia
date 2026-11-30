-- Prove2me | Theorems.hex_36.hex_e0.Thm_GroundTheory_Automorphic_FourierWhittaker_hasDerivAt_partialCoeff
-- name    : GroundTheory.Automorphic.FourierWhittaker.hasDerivAt_partialCoeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:43:14.163136+00:00
-- url     : https://prove2.me/theorems/36e0caab-c16b-4a5f-b6a8-52dbe20d8fa4
-- title:
--   Fourier Whittaker: has Deriv At partial Coeff
-- statement:
--   The Fourier Whittaker construction uses the has Deriv At partial Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L169-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L169-L178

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

theorem GroundTheory.Automorphic.FourierWhittaker.hasDerivAt_partialCoeff {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : IsUSmooth ϕ)
    (Y : archLie K n) (k : ℕ) (g : AdelicGLn.AdelicGL K n) :
    HasDerivAt (fun s => partialCoeff ϕ k (g * oneParam Y s)) (partialCoeff (rDeriv Y ϕ) k g) 0 := by sorry
