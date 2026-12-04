-- Prove2me | Theorems.hex_29.hex_97.Thm_P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipGL__679a76cf7555
-- name    : P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipGL__679a76cf7555
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:12.53565+00:00
-- url     : https://prove2.me/theorems/29974ea4-6be1-5f1f-a467-582807ce967e
-- title:
--   P2 M Ground Theory Automorphic Cuspidal Spectrum continuous unip GL  679a76cf7555: P2 M Ground Theory Automorphic Cuspidal Spectrum continuous unip GL  679a76cf7555
-- statement:
--   The P2 M Ground Theory Automorphic Cuspidal Spectrum continuous unip GL  679a76cf7555 construction uses the P2 M Ground Theory Automorphic Cuspidal Spectrum continuous unip GL  679a76cf7555 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L81-L83

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipGL__679a76cf7555 {r : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] : Continuous (unipGL : (UPos n r → R) → GL (Fin n) R) := by sorry

alias «GroundTheory».«Automorphic».«CuspidalSpectrum».«continuous_unipGL'» := P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipGL__679a76cf7555
