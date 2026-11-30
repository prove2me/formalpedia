-- Prove2me | solution 1 for GlobalTheory.UnipAvg.tsum_setLIntegral_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:49:50.990687+00:00
-- url     : https://prove2.me/submissions/9a1365e0-eeba-485c-bd50-8e3416d1aed3

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
import Theorems.hex_25.hex_a2.Thm_GlobalTheory_UnipAvg_tsum_setLIntegral_eq_cosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg
variable {G U : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
namespace GlobalTheory.UnipAvg
theorem _root_.solution (ι : U →* G) (hι : Function.Injective ι) (hιm : Measurable ι) (ν : Measure U)
    [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (Γ : Subgroup G) (U₀ : Subgroup U) [Countable U₀] (hle : U₀ ≤ Γ.comap ι) {D : Set U}
    (hD : IsFundamentalDomain U₀ D ν)
    (hconj : ∀ γ ∈ Γ, ∃ c : U → U, MeasurePreserving c ν ν ∧ ∀ u, ι (c u) = γ⁻¹ * ι u * γ)
    (φ : G → ℝ≥0∞) (hφ : Measurable φ) :
    ∑' γ : Γ, ∫⁻ u in D, φ ((ι u)⁻¹ * γ) ∂ν = ∑' γ : Γ, ∫⁻ u in D, φ (γ * ι u) ∂ν := by
  haveI : (ι.range.subgroupOf Γ).Normal := ⟨by
    rintro ⟨n, hn⟩ ⟨u, hu⟩ g
    obtain ⟨c, -, hc⟩ := hconj (g : G)⁻¹ (Γ.inv_mem g.2)
    have hu' : ι u = n := hu
    exact ⟨c u, by rw [hc, hu']; simp⟩⟩
  have h1 : ∑' γ : Γ, ∫⁻ u in D, φ ((ι u)⁻¹ * γ) ∂ν = ∑' γ : Γ, ∫⁻ u in D, (fun x => φ x⁻¹) (γ * ι u) ∂ν := by
    rw [← (Equiv.inv Γ).tsum_eq]
    simp
  rw [h1, tsum_setLIntegral_eq_cosets ι hι ν Γ U₀ hle hD (fun x => φ x⁻¹),
    tsum_setLIntegral_eq_cosets ι hι ν Γ U₀ hle hD,
    ← (Equiv.inv (Γ ⧸ ι.range.subgroupOf Γ)).tsum_eq]
  refine tsum_congr fun q => tsum_congr fun _ => ?_
  set t : Γ := (Equiv.inv (Γ ⧸ ι.range.subgroupOf Γ) q).out with ht
  have hmem : t * q.out ∈ ι.range.subgroupOf Γ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ht]
    simp
  obtain ⟨v, hv⟩ := hmem
  have hv' : ι v = (t : G) * (q.out : Γ) := hv
  obtain ⟨c, hcm, hc⟩ := hconj (t : G)⁻¹ (Γ.inv_mem t.2)
  calc ∫⁻ u, φ ((t : G) * ι u)⁻¹ ∂ν = ∫⁻ u, φ (ι u * (t : G)⁻¹) ∂ν := by
        rw [← lintegral_inv_eq_self (μ := ν) (fun u => φ (ι u * (t : G)⁻¹))]
        simp
    _ = ∫⁻ u, φ ((t : G)⁻¹ * ι (c u)) ∂ν := by
        refine lintegral_congr fun u => ?_
        rw [hc]; congr 1; group
    _ = ∫⁻ u, φ ((t : G)⁻¹ * ι u) ∂ν :=
        hcm.lintegral_comp (f := fun u => φ ((t : G)⁻¹ * ι u)) (hφ.comp (hιm.const_mul _))
    _ = ∫⁻ u, φ ((t : G)⁻¹ * ι (v * u)) ∂ν :=
        (lintegral_mul_left_eq_self (fun u => φ ((t : G)⁻¹ * ι u)) v).symm
    _ = _ := by
        refine lintegral_congr fun u => ?_
        rw [map_mul, hv']; congr 1; group
end GlobalTheory.UnipAvg
