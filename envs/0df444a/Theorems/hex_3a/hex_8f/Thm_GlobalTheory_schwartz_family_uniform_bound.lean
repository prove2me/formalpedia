-- Prove2me | Theorems.hex_3a.hex_8f.Thm_GlobalTheory_schwartz_family_uniform_bound
-- name    : GlobalTheory.schwartz_family_uniform_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:47:09.225723+00:00
-- url     : https://prove2.me/theorems/3a8f2403-0ec3-5491-a7c6-8fb42571f7c7
-- title:
--   Global Theory: schwartz family uniform bound
-- statement:
--   The Global Theory construction uses the schwartz family uniform bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformSchwartzSeminormBound.lean#L9-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformSchwartzSeminormBound.lean#L9-L80

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformSchwartzSeminormBound
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped SchwartzMap Uniformity
open GlobalTheory

theorem GlobalTheory.schwartz_family_uniform_bound : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (I : Type)
    (lam : I → SchwartzMap V ℂ →L[ℂ] ℂ) (w : I → ℝ), (∀ i, 0 ≤ w i) →
    (∀ f, ∃ (N : ℕ) (C : ℝ), ∀ i, ‖lam i f‖ ≤ C * w i ^ N) →
    ∃ (N : ℕ) (C : ℝ) (T : Finset (ℕ × ℕ)), ∀ i f,
      ‖lam i f‖ ≤ C * (T.sup (schwartzSeminormFamily ℂ V ℂ)) f * w i ^ N := by sorry
