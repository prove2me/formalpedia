-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwUnfold.lintegral_fd_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:08:33.643713+00:00
-- url     : https://prove2.me/submissions/19d944a0-5ab7-47fa-80cd-5c91e70b09b3

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
namespace GlobalTheory.CompanionTheory.TwUnfold
theorem _root_.solution {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] {Γ : Subgroup G} [Countable Γ]
    {μ : Measure G} [μ.IsMulLeftInvariant] {Fd K : Set G} (hFd : IsFundamentalDomain Γ Fd μ) (hK : MeasurableSet K)
    (Ψ : G → ℝ≥0∞) (hinv : ∀ γ ∈ Γ, ∀ x, Ψ (γ * x) = Ψ x) (hsupp : ∀ x, Ψ x ≠ 0 → ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * k) :
    ∫⁻ x in Fd, Ψ x ∂μ ≤ ∫⁻ x in K, Ψ x ∂μ := by
  have hW : MeasurableSet (⋃ g : Γ, g • K) := MeasurableSet.iUnion fun g => hK.const_smul g
  have h1 : ∫⁻ x in Fd, Ψ x ∂μ = ∫⁻ x in Fd, (⋃ g : Γ, g • K).indicator Ψ x ∂μ := by
    refine lintegral_congr fun x => ?_
    by_cases hx : Ψ x = 0
    · by_cases hm : x ∈ ⋃ g : Γ, g • K
      · rw [indicator_of_mem hm]
      · rw [indicator_of_notMem hm, hx]
    · obtain ⟨γ, hγ, k, hk, rfl⟩ := hsupp x hx
      rw [indicator_of_mem]
      exact mem_iUnion.2 ⟨⟨γ, hγ⟩, ⟨k, hk, rfl⟩⟩
  rw [h1, setLIntegral_indicator hW, iUnion_inter, hFd.setLIntegral_eq_tsum' Ψ K]
  refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun g => le_of_eq ?_)
  refine lintegral_congr fun x => ?_
  exact (hinv _ (g⁻¹ : Γ).2 x).symm
end GlobalTheory.CompanionTheory.TwUnfold
