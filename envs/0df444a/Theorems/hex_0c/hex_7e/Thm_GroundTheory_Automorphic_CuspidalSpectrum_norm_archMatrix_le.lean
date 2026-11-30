-- Prove2me | Theorems.hex_0c.hex_7e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_archMatrix_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.norm_archMatrix_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:01.929311+00:00
-- url     : https://prove2.me/theorems/0c7e9bc2-0e14-5506-8e8c-4bab9de90e7c
-- title:
--   Cuspidal Spectrum: norm arch Matrix le
-- statement:
--   The Cuspidal Spectrum construction uses the norm arch Matrix le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L38-L53

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.norm_archMatrix_le {M : ArchMatrix K n} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, ‖(M : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j‖ ≤ c) :
    ‖M‖ ≤ n * c := by sorry
