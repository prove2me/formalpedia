-- Prove2me | solution 2 for GlobalTheory.Ker.isOpen_doubleCoset_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T17:38:13.276451+00:00
-- url     : https://prove2.me/submissions/982326d9-362d-4974-88c6-e4c40fe19aa8

import Mathlib
import Definitions.hex_ab.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_Fischer
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegralFundamentalDomainEqSumDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.Ker
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Matrix Complex NumberField MeasureTheory
open scoped ComplexConjugate ComplexOrder Real Classical
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Pointwise
theorem solution (Γ K : Subgroup G) (hK : IsOpen (K : Set G)) (a : G) :
    IsOpen {x : G | ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k} := by
  have e : {x : G | ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k} = ⋃ γ ∈ (Γ : Set G), (γ * a) • (K : Set G) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_smul_set, smul_eq_mul, SetLike.mem_coe, exists_prop]
    constructor
    · rintro ⟨γ, hγ, k, hk, rfl⟩; exact ⟨γ, hγ, k, hk, rfl⟩
    · rintro ⟨γ, hγ, k, hk, rfl⟩; exact ⟨γ, hγ, k, hk, rfl⟩
  rw [e]
  exact isOpen_biUnion fun γ _ => hK.smul _

