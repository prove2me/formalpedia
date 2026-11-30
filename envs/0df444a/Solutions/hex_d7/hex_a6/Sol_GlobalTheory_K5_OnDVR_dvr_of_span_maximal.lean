-- Prove2me | solution 1 for GlobalTheory.K5.OnDVR.dvr_of_span_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:54:05.140746+00:00
-- url     : https://prove2.me/submissions/93cd8a6f-6afd-4aed-bd08-07110ffc7cf2

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
namespace GlobalTheory.K5.OnDVR
theorem _root_.solution {S : Type*} [CommRing S] [IsNoetherianRing S] (π : S)
    (hmax : (Ideal.span {π}).IsMaximal) (hall : ∀ M : Ideal S, M.IsMaximal → π ∈ M)
    (hnil : ¬ IsNilpotent π) :
    ∃ _ : IsDomain S, IsDiscreteValuationRing S ∧ Irreducible π := by
  have huniq : ∀ M : Ideal S, M.IsMaximal → M = Ideal.span {π} := fun M hM =>
    (hmax.eq_of_le hM.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (hall M hM))).symm
  haveI : IsLocalRing S := IsLocalRing.of_unique_max_ideal ⟨_, hmax, huniq⟩
  have hm : IsLocalRing.maximalIdeal S = Ideal.span {π} := huniq _ inferInstance
  have hfac : ∀ a : S, a ≠ 0 → ∃ (k : ℕ) (u : S), IsUnit u ∧ a = π ^ k * u := by
    intro a ha
    classical
    have hex : ∃ k : ℕ, ¬ π ^ k ∣ a := by
      by_contra hcon
      push_neg at hcon
      have hb := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {π}) hmax.ne_top
      have : a ∈ (⨅ i : ℕ, (Ideal.span {π}) ^ i) := by
        rw [Ideal.mem_iInf]
        intro i
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact hcon i
      rw [hb] at this
      exact ha this
    have h0 : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h] at this
      simp at this
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h1 : π ^ k ∣ a := by
      by_contra h
      have := Nat.find_min' hex h
      omega
    have h2 : ¬ π ^ (k + 1) ∣ a := by
      have := Nat.find_spec hex
      rwa [hk] at this
    obtain ⟨u, rfl⟩ := h1
    refine ⟨k, u, ?_, rfl⟩
    by_contra hu
    have : u ∈ IsLocalRing.maximalIdeal S := hu
    rw [hm, Ideal.mem_span_singleton] at this
    exact h2 (by rw [pow_succ]; exact mul_dvd_mul_left _ this)
  haveI : NoZeroDivisors S := ⟨fun {a b} hab => by
    by_contra hcon
    push_neg at hcon
    obtain ⟨k, u, hu, rfl⟩ := hfac a hcon.1
    obtain ⟨l, v, hv, rfl⟩ := hfac b hcon.2
    apply hnil
    refine ⟨k + l, ?_⟩
    have : π ^ (k + l) * (u * v) = 0 := by rw [← hab]; ring
    exact ((hu.mul hv).mul_left_eq_zero).1 this⟩
  haveI : IsDomain S := NoZeroDivisors.to_isDomain S
  have hπ0 : π ≠ 0 := fun h => hnil (h ▸ IsNilpotent.zero)
  have hnf : ¬ IsField S := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact hπ0
  have hp : (IsLocalRing.maximalIdeal S).IsPrincipal := ⟨⟨π, hm⟩⟩
  haveI : IsDiscreteValuationRing S := ((IsDiscreteValuationRing.TFAE S hnf).out 0 4).2 hp
  exact ⟨inferInstance, inferInstance, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 hm⟩
end GlobalTheory.K5.OnDVR
