-- Prove2me | solution 1 for GlobalTheory.FoldLe.sum_translates_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:50:21.74227+00:00
-- url     : https://prove2.me/submissions/fce69357-13b3-4031-b9ad-1083418817d1

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral
import Theorems.hex_10.hex_ec.Thm_GlobalTheory_FoldLe_tsum_lintegral_le
import Theorems.hex_e1.hex_9c.Thm_GlobalTheory_FoldLe_measurableConstSMul_subgroup
import Theorems.hex_c5.hex_dd.Thm_GlobalTheory_FoldLe_smulInvariant_subgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.FoldLe
namespace GlobalTheory.FoldLe
theorem _root_.solution {G G₁ : Type} [Group G] [MeasurableSpace G] [Group G₁]
    (N Q : Subgroup G) (Γ : Subgroup G₁) (μN : Measure N) (ι : G₁ → G) (𝓕 : Set N) (D₀ : Set G)
    [Countable Q] [Countable Γ] (hD₀ : MeasurableSet D₀)
    (hmulG : ∀ g : G, Measurable (g * ·)) (hmulrG : ∀ g : G, Measurable (· * g))
    (hιQ : ∀ γ ∈ Γ, ι γ ∈ Q) (huniq : ∀ q ∈ Q, ∃! γ : Γ, (ι γ)⁻¹ * q ∈ N)
    (hswap : ∀ γ ∈ Γ, ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ n, f (n.1 * ι γ) ∂μN = ∫⁻ n, f (ι γ * n.1) ∂μN)
    [μN.IsMulLeftInvariant] (h𝓕 : IsFundamentalDomain (Q.subgroupOf N) 𝓕 μN)
    (x : G) (hx : ∀ᵐ n ∂μN, ∑' q : Q, D₀.indicator 1 ((q : G) * (n.1 * x)) ≤ (1 : ℝ≥0∞)) :
    ∑' γ : Γ, ∫⁻ n, D₀.indicator 1 (n.1 * ι γ * x) ∂μN ≤ μN 𝓕 := by
  haveI : Countable (Q.subgroupOf N) := by
    refine Function.Injective.countable
      (f := fun ν : Q.subgroupOf N => (⟨((ν : N) : G), Subgroup.mem_subgroupOf.1 ν.2⟩ : Q)) ?_
    intro a b h
    have h' : ((a : N) : G) = ((b : N) : G) := by simpa using congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  have hmulN : ∀ g : N, Measurable (g * ·) := fun g =>
    ((hmulG (g : G)).comp measurable_subtype_coe).subtype_mk
  haveI := measurableConstSMul_subgroup (Q.subgroupOf N) hmulN
  haveI := smulInvariant_subgroup (Q.subgroupOf N) μN hmulN
  have hmeas : Measurable fun y : G => D₀.indicator (1 : G → ℝ≥0∞) (y * x) :=
    (measurable_const.indicator hD₀).comp (hmulrG x)

  have hmemQ : ∀ p : Γ × Q.subgroupOf N, ι p.1 * ((p.2 : N) : G) ∈ Q := fun p =>
    Q.mul_mem (hιQ _ p.1.2) (Subgroup.mem_subgroupOf.1 p.2.2)
  let e : Γ × Q.subgroupOf N → Q := fun p => ⟨ι p.1 * ((p.2 : N) : G), hmemQ p⟩
  have he : Function.Injective e := by
    rintro ⟨γ, ν⟩ ⟨γ', ν'⟩ h
    have h' : ι γ * ((ν : N) : G) = ι γ' * ((ν' : N) : G) := congrArg Subtype.val h
    obtain ⟨γ₀, -, hγ₀⟩ := huniq _ (hmemQ (γ, ν))
    have h1 : γ = γ₀ := hγ₀ γ (by simp)
    have h2 : γ' = γ₀ := hγ₀ γ' (by
      show (ι γ')⁻¹ * (ι γ * ((ν : N) : G)) ∈ N
      rw [h']; simp)
    have hγ : γ = γ' := h1.trans h2.symm
    subst hγ
    have : ((ν : N) : G) = ((ν' : N) : G) := mul_left_cancel h'
    have : ν = ν' := Subtype.ext (Subtype.ext this)
    rw [this]
  calc ∑' γ : Γ, ∫⁻ n, D₀.indicator 1 (n.1 * ι γ * x) ∂μN
      = ∑' γ : Γ, ∑' ν : Q.subgroupOf N, ∫⁻ n in 𝓕,
          D₀.indicator 1 (ι γ * ((ν : N) : G) * (n.1 * x)) ∂μN := by
        congr 1; ext γ
        rw [hswap γ γ.2 _ hmeas, h𝓕.lintegral_eq_tsum'']
        congr 1; ext ν; congr 1; ext n
        simp only [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, mul_assoc]
    _ ≤ ∑' γ : Γ, ∫⁻ n in 𝓕, ∑' ν : Q.subgroupOf N,
          D₀.indicator 1 (ι γ * ((ν : N) : G) * (n.1 * x)) ∂μN :=
        ENNReal.tsum_le_tsum fun γ => tsum_lintegral_le _ _
    _ ≤ ∫⁻ n in 𝓕, ∑' γ : Γ, ∑' ν : Q.subgroupOf N,
          D₀.indicator 1 (ι γ * ((ν : N) : G) * (n.1 * x)) ∂μN := tsum_lintegral_le _ _
    _ ≤ ∫⁻ n in 𝓕, ∑' q : Q, D₀.indicator 1 ((q : G) * (n.1 * x)) ∂μN := by
        refine lintegral_mono fun n => ?_
        rw [← ENNReal.tsum_prod]
        exact ENNReal.tsum_comp_le_tsum_of_injective he
          (fun q : Q => D₀.indicator (1 : G → ℝ≥0∞) ((q : G) * (n.1 * x)))
    _ ≤ ∫⁻ n in 𝓕, 1 ∂μN := lintegral_mono_ae (ae_restrict_of_ae hx)
    _ = μN 𝓕 := setLIntegral_one _
end GlobalTheory.FoldLe
