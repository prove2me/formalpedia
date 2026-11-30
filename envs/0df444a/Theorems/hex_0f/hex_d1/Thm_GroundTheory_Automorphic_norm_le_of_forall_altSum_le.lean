-- Prove2me | Theorems.hex_0f.hex_d1.Thm_GroundTheory_Automorphic_norm_le_of_forall_altSum_le
-- name    : GroundTheory.Automorphic.norm_le_of_forall_altSum_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:01:32.151319+00:00
-- url     : https://prove2.me/theorems/0fd1df6e-2337-5bf9-b60a-2c9f8130061b
-- title:
--   Automorphic: norm le of forall alt Sum le
-- statement:
--   The Automorphic construction uses the norm le of forall alt Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L34-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L34-L80

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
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
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
variable {V : Type*} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsAddRightInvariant]
  {L : AddSubgroup V} [Countable L] {D : Set V}

theorem GroundTheory.Automorphic.norm_le_of_forall_altSum_le (hD : IsAddFundamentalDomain L D ν) (hD1 : ν D = 1) :
    ∀ (k : ℕ) (h : V → ℂ), (∀ ξ ∈ L, ∀ s, h (ξ + s) = h s) →
      (∀ t, IntegrableOn (fun y => h (t + y)) D ν) → ∫ y in D, h y ∂ν = 0 →
      ∀ B : ℝ, (∀ y : Fin k → V, (∀ i, y i ∈ D) → ‖altSum k h y 0‖ ≤ B) → ‖h 0‖ ≤ B
  := by sorry
