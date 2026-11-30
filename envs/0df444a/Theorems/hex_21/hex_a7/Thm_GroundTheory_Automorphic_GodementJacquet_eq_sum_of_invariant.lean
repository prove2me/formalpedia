-- Prove2me | Theorems.hex_21.hex_a7.Thm_GroundTheory_Automorphic_GodementJacquet_eq_sum_of_invariant
-- name    : GroundTheory.Automorphic.GodementJacquet.eq_sum_of_invariant
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:45:41.285033+00:00
-- url     : https://prove2.me/theorems/21a77d82-b320-46ce-a7b5-7eeb1a459761
-- title:
--   Godement Jacquet: eq sum of invariant
-- statement:
--   The Godement Jacquet construction uses the eq sum of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L23-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L23-L82

import Mathlib
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G W}

theorem GroundTheory.Automorphic.GodementJacquet.eq_sum_of_invariant (hρ : IsSmooth ρ) {K : Subgroup G} (hKc : IsCompact (K : Set G))
    (hKo : IsOpen (K : Set G)) [FiniteDimensional ℂ (fixedVectors ρ K)]
    (T : smoothVectors (Representation.dual ρ) →ₗ[ℂ] ℂ)
    (hT : ∀ k ∈ K, ∀ μ, T (contragredient ρ k μ) = T μ)
    (μ : smoothVectors (Representation.dual ρ)) :
    T μ = ∑ i, (μ : Module.Dual ℂ W) (Module.finBasis ℂ (fixedVectors ρ K) i : W) *
      T ((extendFixed hρ hKc hKo ((Module.finBasis ℂ (fixedVectors ρ K)).coord i) :
        fixedVectors (contragredient ρ) K) : smoothVectors (Representation.dual ρ)) := by sorry
