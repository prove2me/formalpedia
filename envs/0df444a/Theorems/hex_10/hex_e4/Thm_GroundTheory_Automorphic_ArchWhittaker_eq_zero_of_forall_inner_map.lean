-- Prove2me | Theorems.hex_10.hex_e4.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_forall_inner_map
-- name    : GroundTheory.Automorphic.ArchWhittaker.eq_zero_of_forall_inner_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:53:48.532054+00:00
-- url     : https://prove2.me/theorems/10e431c1-f824-4cc1-b199-83153ca2fbae
-- title:
--   Arch Whittaker: eq zero of forall inner map
-- statement:
--   The Arch Whittaker construction uses the eq zero of forall inner map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/MultOne.lean#L145-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/MultOne.lean#L145-L158

import Mathlib
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ComplexConjugate ComplexStarModule
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem GroundTheory.Automorphic.ArchWhittaker.eq_zero_of_forall_inner_map {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : UnitaryRep G H} (hρ : ρ.IsIrreducible) {x y : H} (hx : x ≠ 0)
    (h : ∀ g, ⟪y, ρ g x⟫_ℂ = 0) : y = 0 := by sorry
