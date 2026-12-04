-- Prove2me | Theorems.hex_47.hex_42.Thm_GroundTheory_Automorphic_CuspidalSpectrum_hasDerivAt_archExp
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.hasDerivAt_archExp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:46.99245+00:00
-- url     : https://prove2.me/theorems/47428bfb-13ed-5e4e-bc4a-3eb068d5864f
-- title:
--   Cuspidal Spectrum: has Deriv At arch Exp
-- statement:
--   The Cuspidal Spectrum construction uses the has Deriv At arch Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L67-L81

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.hasDerivAt_archExp (ψ : archSmooth K n) (g : AdelicGLn.AdelicGL K n) (Y : ArchMatrix K n)
    (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => (ψ : AdelicGLn.AdelicGL K n → ℂ) (g * archExp (s • Y)))
      ((uAction (UniversalEnvelopingAlgebra.ι ℝ (lieOf Y)) ψ : AdelicGLn.AdelicGL K n → ℂ)
        (g * archExp (s₀ • Y))) s₀ := by sorry
