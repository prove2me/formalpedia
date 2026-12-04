-- Prove2me | Theorems.hex_41.hex_28.Thm_GroundTheory_Automorphic_CuspidalSpectrum_hasDerivAt_diffSum
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.hasDerivAt_diffSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:41.479935+00:00
-- url     : https://prove2.me/theorems/4128b3f3-848b-5bd1-b1a6-90c53afb97c7
-- title:
--   Cuspidal Spectrum: has Deriv At diff Sum
-- statement:
--   The Cuspidal Spectrum construction uses the has Deriv At diff Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L119-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L119-L143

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.hasDerivAt_diffSum (ψ : archSmooth K n) (x : AdelicGLn.AdelicGL K n) (Y₀ : ArchMatrix K n)
    {k : ℕ} (Y : Fin k → ArchMatrix K n) (hc : ∀ i, Commute Y₀ (Y i)) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => diffSum (ψ : AdelicGLn.AdelicGL K n → ℂ) (x * archExp (s • Y₀)) Y)
      (diffSum (uAction (UniversalEnvelopingAlgebra.ι ℝ (lieOf Y₀)) ψ : AdelicGLn.AdelicGL K n → ℂ)
        (x * archExp (s₀ • Y₀)) Y) s₀ := by sorry
