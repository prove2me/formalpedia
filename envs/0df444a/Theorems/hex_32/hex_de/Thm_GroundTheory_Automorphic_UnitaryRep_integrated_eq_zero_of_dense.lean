-- Prove2me | Theorems.hex_32.hex_de.Thm_GroundTheory_Automorphic_UnitaryRep_integrated_eq_zero_of_dense
-- name    : GroundTheory.Automorphic.UnitaryRep.integrated_eq_zero_of_dense
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:18:04.210151+00:00
-- url     : https://prove2.me/theorems/32de5340-6afa-5bfd-999e-e5456b16e8db
-- title:
--   Unitary Rep: integrated eq zero of dense
-- statement:
--   The Unitary Rep construction uses the integrated eq zero of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L199-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/NormOne.lean#L199-L223

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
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
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.UnitaryRep.integrated_eq_zero_of_dense {G : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep G H)
    (ν : Measure G) [IsFiniteMeasureOnCompacts ν] (P : CompactlySupportedContinuousMap G ℂ → Prop)
    (hP : ∀ (g : CompactlySupportedContinuousMap G ℂ) (ε : ℝ), 0 < ε →
      ∃ f, P f ∧ ∫ x, ‖g x - f x‖ ∂ν ≤ ε)
    {v : H} (h : ∀ f, P f → π.integrated ν (UnitaryRep.ccToL1 ν f) v = 0)
    (g : CompactlySupportedContinuousMap G ℂ) : π.integrated ν (UnitaryRep.ccToL1 ν g) v = 0 := by sorry
