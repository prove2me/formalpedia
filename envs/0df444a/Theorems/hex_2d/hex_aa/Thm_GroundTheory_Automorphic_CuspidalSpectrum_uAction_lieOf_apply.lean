-- Prove2me | Theorems.hex_2d.hex_aa.Thm_GroundTheory_Automorphic_CuspidalSpectrum_uAction_lieOf_apply
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.uAction_lieOf_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:45:17.620006+00:00
-- url     : https://prove2.me/theorems/2daacad9-8e54-5538-b2b9-80bf05b85f78
-- title:
--   Cuspidal Spectrum: u Action lie Of apply
-- statement:
--   The Cuspidal Spectrum construction uses the u Action lie Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L193-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L193-L201

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.uAction_lieOf_apply (Y : ArchMatrix K n) (ψ : archSmooth K n) (g : AdelicGLn.AdelicGL K n) :
    (uAction (UniversalEnvelopingAlgebra.ι ℝ (lieOf Y)) ψ : AdelicGLn.AdelicGL K n → ℂ) g =
      ∑ j, ((archBasis K n).repr Y j : ℂ) *
        (uAction (UniversalEnvelopingAlgebra.ι ℝ (lieOf (archBasis K n j))) ψ :
          AdelicGLn.AdelicGL K n → ℂ) g := by sorry
