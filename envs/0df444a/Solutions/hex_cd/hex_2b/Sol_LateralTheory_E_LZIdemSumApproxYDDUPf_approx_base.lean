-- Prove2me | solution 1 for LateralTheory.E.LZIdemSumApproxYDDUPf.approx_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:28:28.404064+00:00
-- url     : https://prove2.me/submissions/cfb05b2f-48fe-4869-a6a1-8de82420240a

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
namespace LateralTheory.E.LZIdemSumApproxYDDUPf
theorem _root_.solution {A : Type} [CommRing A] [IsLocalRing A] (S : Set A) (hS : S.Finite) :
    ∃ (A' : Type) (_ : CommRing A') (_ : IsLocalRing A') (_ : IsNoetherianRing A') (φ : A' →+* A),
    (∀ a ∈ S, ∃ a', φ a' = a ∧ (a ∈ IsLocalRing.maximalIdeal A → a' ∈ IsLocalRing.maximalIdeal A')) ∧
    (∀ a' ∈ IsLocalRing.maximalIdeal A', φ a' ∈ IsLocalRing.maximalIdeal A) := by
  let A₀ := Subring.closure S
  have : IsNoetherianRing A₀ := is_noetherian_subring_closure S hS
  let g : A₀ →+* A := A₀.subtype
  let P₀ : Ideal A₀ := (IsLocalRing.maximalIdeal A).comap g
  have : P₀.IsPrime := Ideal.comap_isPrime _ _
  let A' := Localization.AtPrime P₀
  have : IsNoetherianRing A' := IsLocalization.isNoetherianRing P₀.primeCompl A' inferInstance
  have hu : ∀ y : P₀.primeCompl, IsUnit (g y) := by
    intro y
    by_contra h
    exact y.2 (show (y : A₀) ∈ P₀ from h)
  let φ : A' →+* A := IsLocalization.lift (M := P₀.primeCompl) hu
  refine ⟨A', inferInstance, inferInstance, inferInstance, φ, ?_, ?_⟩
  · intro a ha
    refine ⟨algebraMap A₀ A' ⟨a, Subring.subset_closure ha⟩, IsLocalization.lift_eq _ _, fun hm => ?_⟩
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff A' P₀]
    exact hm
  · intro a' ha'
    obtain ⟨x, s, rfl⟩ := IsLocalization.mk'_surjective P₀.primeCompl a'
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff A' P₀] at ha'
    simp only [φ, IsLocalization.lift_mk']
    exact Ideal.mul_mem_right _ _ ha'
end LateralTheory.E.LZIdemSumApproxYDDUPf
