-- Prove2me | Theorems.hex_37.hex_b5.Thm_GroundTheory_Automorphic_CuspidalSpectrum_posIdele_inv_mul
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.posIdele_inv_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:02.526+00:00
-- url     : https://prove2.me/theorems/37b59d24-6ba8-5670-994f-7e9af067721b
-- title:
--   Cuspidal Spectrum: pos Idele inv mul
-- statement:
--   The Cuspidal Spectrum construction uses the pos Idele inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L189-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L189-L195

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.posIdele_inv_mul {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    (posIdele (K := K) s hs)⁻¹ * posIdele ρ hρ = posIdele (s⁻¹ * ρ) (mul_pos (inv_pos.2 hs) hρ) := by sorry
