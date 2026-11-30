-- Prove2me | Theorems.hex_07.hex_43.Thm_GroundTheory_Automorphic_FourierWhittaker_expG_smul_dirY
-- name    : GroundTheory.Automorphic.FourierWhittaker.expG_smul_dirY
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:43:16.703509+00:00
-- url     : https://prove2.me/theorems/0743ba2b-8297-4fa0-85b6-6cc78870cd7a
-- title:
--   Fourier Whittaker: exp G smul dir Y
-- statement:
--   The Fourier Whittaker construction uses the exp G smul dir Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L217-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L217-L235

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem GroundTheory.Automorphic.FourierWhittaker.expG_smul_dirY (k : ℕ) (g : AdelicGLn.AdelicGL K n) (p : Fin k × BIdx K) (s : ℝ) :
    (isExpLieAlgebra K n).expG (s • dirY k g p) =
      (archPt g)⁻¹ * (isExpLieAlgebra K n).expG (s • ⟨dirMat k p, Submodule.mem_top⟩) *
        archPt g := by sorry
