-- Prove2me | solution 1 for GlobalTheory.KZ.FinLev.const_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:23:27.402533+00:00
-- url     : https://prove2.me/submissions/a182f5b6-2da5-449b-a0d2-2726a297c9bd

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUnStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Theorems.hex_44.hex_70.Thm_GlobalTheory_KZ_FinLev_isOpen_Hs
import Theorems.hex_23.hex_0a.Thm_GlobalTheory_KZ_FinLev_isPreconnected_Hs
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_10.hex_20.Thm_GlobalTheory_KZ_MeroRoot_isOpen_Hs
import Theorems.hex_19.hex_3a.Thm_GlobalTheory_KZ_ValAt_isOpen_Hs
import Theorems.hex_fa.hex_81.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_const_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Matrix GlobalTheory.KZ Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
theorem _root_.solution {u v : ℂ → ℂ} (hu : DifferentiableOn ℂ u Hs) (hv : DifferentiableOn ℂ v Hs) {m : ℕ}
    (hm : 0 < m) (h : ∀ z ∈ Hs, u z ^ m = v z ^ m) {z₀ : ℂ} (hz₀ : z₀ ∈ Hs) (hv0 : v z₀ ≠ 0) :
    ∃ ζ : ℂ, ζ ^ m = 1 ∧ ∀ z ∈ Hs, u z = ζ * v z := by
  set ζ := u z₀ / v z₀ with hζdef
  have hζ : ζ ^ m = 1 := by rw [hζdef, div_pow, h z₀ hz₀, div_self (pow_ne_zero _ hv0)]
  refine ⟨ζ, hζ, ?_⟩
  have hn : Hs ∈ 𝓝 z₀ := isOpen_Hs.mem_nhds hz₀
  have hvc : ContinuousAt v z₀ := hv.continuousOn.continuousAt hn
  have hcont : ContinuousAt (fun z => u z / v z) z₀ := (hu.continuousOn.continuousAt hn).div hvc hv0
  let T : Finset ℂ := (Polynomial.nthRootsFinset m (1 : ℂ)).erase ζ
  have hT : IsClosed (T : Set ℂ) := T.finite_toSet.isClosed
  have hnT : (T : Set ℂ)ᶜ ∈ 𝓝 ζ := hT.isOpen_compl.mem_nhds (by simp [T])
  have h1 : ∀ᶠ z in 𝓝 z₀, u z / v z ∈ (T : Set ℂ)ᶜ := hcont hnT
  have h2 : ∀ᶠ z in 𝓝 z₀, v z ≠ 0 := hvc.eventually_ne hv0
  have hloc : u =ᶠ[𝓝 z₀] fun z => ζ * v z := by
    filter_upwards [h1, h2, hn] with z h1 h2 h3
    have hr : (u z / v z) ^ m = 1 := by rw [div_pow, h z h3, div_self (pow_ne_zero _ h2)]
    have hmem : u z / v z ∈ Polynomial.nthRootsFinset m (1 : ℂ) := (Polynomial.mem_nthRootsFinset hm 1).2 hr
    have he : u z / v z = ζ := by
      by_contra hne
      exact h1 (Finset.mem_erase.2 ⟨hne, hmem⟩)
    rw [← he, div_mul_cancel₀ _ h2]
  have hua : AnalyticOnNhd ℂ u Hs := hu.analyticOnNhd isOpen_Hs
  have hva : AnalyticOnNhd ℂ (fun z => ζ * v z) Hs := (hv.const_mul ζ).analyticOnNhd isOpen_Hs
  exact fun z hz => hua.eqOn_of_preconnected_of_eventuallyEq hva isPreconnected_Hs hz₀ hloc hz
end GlobalTheory.KZ.FinLev
