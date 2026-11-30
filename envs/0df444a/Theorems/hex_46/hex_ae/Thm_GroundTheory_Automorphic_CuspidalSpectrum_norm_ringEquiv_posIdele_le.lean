-- Prove2me | Theorems.hex_46.hex_ae.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_ringEquiv_posIdele_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.norm_ringEquiv_posIdele_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:03.250237+00:00
-- url     : https://prove2.me/theorems/46ae426f-7a1d-5559-9feb-d5731eb5d25a
-- title:
--   Cuspidal Spectrum: norm ring Equiv pos Idele le
-- statement:
--   The Cuspidal Spectrum construction uses the norm ring Equiv pos Idele le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L112-L115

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.norm_ringEquiv_posIdele_le {s : ℝ} (hs : 0 < s) :
    ‖InfiniteAdeleRing.ringEquiv_mixedSpace K ((posIdele (K := K) s hs : 𝔸[K]).1)‖ ≤ s := by sorry
