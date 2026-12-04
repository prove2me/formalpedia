-- Prove2me | Theorems.hex_1a.hex_60.Thm_GroundTheory_Automorphic_CuspidalSpectrum_encard_le_of_subset_biUnion
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.encard_le_of_subset_biUnion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:41.271346+00:00
-- url     : https://prove2.me/theorems/1a60c79c-2321-5b89-afe3-06482d7432f6
-- title:
--   Cuspidal Spectrum: encard le of subset bi Union
-- statement:
--   The Cuspidal Spectrum construction uses the encard le of subset bi Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsNormRconvLeSiegel.lean#L102-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsNormRconvLeSiegel.lean#L102-L123

import Mathlib
import Definitions.hex_ba.hex_e5.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_RconvDiff
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.encard_le_of_subset_biUnion {α ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Set α)
    {m : ℕ} (hm : ∀ i ∈ s, (A i).encard ≤ m) {B : Set α} (hB : B ⊆ ⋃ i ∈ s, A i) :
    B.encard ≤ s.card * m := by sorry
