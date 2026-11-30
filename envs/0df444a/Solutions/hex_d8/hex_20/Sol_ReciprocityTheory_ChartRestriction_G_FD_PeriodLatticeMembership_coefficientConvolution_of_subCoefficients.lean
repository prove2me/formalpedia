-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.PeriodLatticeMembership.coefficientConvolution_of_subCoefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:29:50.70622+00:00
-- url     : https://prove2.me/submissions/e0a74250-6035-4fc8-a8f0-0121592d7db0

import Definitions.hex_ad.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowMeanContinuity
import Definitions.hex_a5.hex_c3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourMul
import Definitions.hex_46.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoefficientConvolutionOfSubCoefficients
import Theorems.hex_4b.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_omc_li
import Theorems.hex_92.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_scaledPeriod_mem_left
import Theorems.hex_e3.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_scaledPeriod_mem_right
import Theorems.hex_cf.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_scaledPeriod_mem_sum
import Theorems.hex_a9.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_fj_eq_zero_of_not_freq
import Theorems.hex_3b.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_sec_mul
import Theorems.hex_33.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_exists_e
import Theorems.hex_d1.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_Om_open
import Theorems.hex_8c.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_zero_mem_Om
import Theorems.hex_db.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_hline_diff
import Theorems.hex_9c.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_FD_PeriodLatticeMembership_hline_per
import Theorems.hex_01.hex_3d.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_four_mul__6fe18a244e26


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.PeriodLatticeMembership
open NumberField Complex Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.L2DbarEstimates.Y
  ReciprocityTheory.ChartRestriction.G.FD.EmbeddingHermitianPairs ReciprocityTheory.ChartRestriction.G.FD.AdmissibleHermitianColumns ReciprocityTheory.ChartRestriction.G.FD.TransvectionPeriodicity
  ReciprocityTheory.ChartRestriction.G.FD.RealEmbeddingCharacters
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.FD.PeriodLatticeMembership
theorem _root_.solution (hsub : SubCoeffSt (E := E)) : CoefficientConvolution (E := E) := by
  intro r X la la' P Q hP hQ _ _ ξ hξ x hx ν
  set ω := omc X la la' with hωdef
  have hωi := omc_li X la la'
  obtain ⟨e, he_k, he_inj, he_sub, he_surj⟩ := exists_e ω hωi
  have hPQ := sec_mul X hP hQ
  have cP : ∀ k, X.fj la ξ (e k) P x = fourCoeff (hline X P ξ x ω) 0 k := fun k =>
    (hsub r X la P hP ξ hξ x hx ω (scaledPeriod_mem_left X la la') hωi k (e k) (fun j => (he_k k j).symm)).symm
  have cQ : ∀ k, X.fj la' ξ (e k) Q x = fourCoeff (hline X Q ξ x ω) 0 k := fun k =>
    (hsub r X la' Q hQ ξ hξ x hx ω (scaledPeriod_mem_right X la la') hωi k (e k) (fun j => (he_k k j).symm)).symm
  have cPQ : ∀ k, X.fj (la + la') ξ (e k) (P * Q) x = fourCoeff (hline X (P * Q) ξ x ω) 0 k := fun k =>
    (hsub r X (la + la') (P * Q) hPQ ξ hξ x hx ω (scaledPeriod_mem_sum X la la') hωi k (e k)
      (fun j => (he_k k j).symm)).symm
  have z : ∀ (la0 : Wt X.Ψ r) (P0 : Frame X.Ψ r → ℂ), (∀ j, ω j ∈ X.periods la0) →
      ∀ ν' : X.Ψ → ℝ, ν' ∉ Set.range e → X.fj la0 ξ ν' P0 x = 0 := by
    intro la0 P0 hmem ν' hν'
    apply fj_eq_zero_of_not_freq
    intro hfreq
    apply hν'
    obtain ⟨k, hk⟩ := he_surj ν' (fun j => hfreq _ (hmem j))
    exact ⟨k, hk⟩
  have he_add : ∀ k k', e (k + k') = e k + e k' := fun k k' => by
    have := he_sub (k + k') k'
    rw [add_sub_cancel_right] at this
    rw [this]; abel
  by_cases hν : ν ∈ Set.range e
  · obtain ⟨k0, rfl⟩ := hν
    have hfm := four_mul' (Fintype.card X.Ψ) (Om ξ x ω) (hline X P ξ x ω) (hline X Q ξ x ω)
      (Om_open ξ hx ω) (hline_diff hP.1 hξ.2.1 hx ω) (hline_diff hQ.1 hξ.2.1 hx ω)
      (hline_per hP hξ hx ω (scaledPeriod_mem_left X la la')) (hline_per hQ hξ hx ω (scaledPeriod_mem_right X la la')) 0
      (zero_mem_Om hξ.2.1 hx ω) k0
    have hprod : hline X P ξ x ω * hline X Q ξ x ω = hline X (P * Q) ξ x ω := rfl
    rw [hprod, ← cPQ] at hfm
    rw [← he_inj.hasSum_iff (fun ν' hν' => by rw [z la P (scaledPeriod_mem_left X la la') ν' hν', zero_mul])]
    convert hfm using 1
    funext k'
    simp only [Function.comp_apply]
    rw [← he_sub, cP, cQ]
  · rw [z (la + la') (P * Q) (scaledPeriod_mem_sum X la la') ν hν]
    convert hasSum_zero with ν'
    by_cases h' : ν' ∈ Set.range e
    · obtain ⟨k', rfl⟩ := h'
      have : ν - e k' ∉ Set.range e := by
        rintro ⟨k'', hk''⟩
        apply hν
        refine ⟨k'' + k', ?_⟩
        rw [he_add, hk'']
        abel
      rw [z la' Q (scaledPeriod_mem_right X la la') _ this, mul_zero]
    · rw [z la P (scaledPeriod_mem_left X la la') _ h', zero_mul]
end ReciprocityTheory.ChartRestriction.G.FD.PeriodLatticeMembership
