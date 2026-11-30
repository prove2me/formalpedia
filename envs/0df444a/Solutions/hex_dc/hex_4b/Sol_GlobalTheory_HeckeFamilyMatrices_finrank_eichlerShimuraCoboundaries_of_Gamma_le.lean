-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.finrank_eichlerShimuraCoboundaries_of_Gamma_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:56:44.194985+00:00
-- url     : https://prove2.me/submissions/f8c97beb-4ce2-4e62-a744-708393dd78b0

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_9d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCoboundariesOfGammaLe
import Theorems.hex_f9.hex_26.Thm_GlobalTheory_HeckeFamilyMatrices_CobDim_upU_mem
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeFamilyMatrices_CobDim_loU_mem
import Theorems.hex_9d.hex_8b.Thm_GlobalTheory_HeckeFamilyMatrices_CobDim_eq_const_of_shift
import Theorems.hex_fb.hex_3d.Thm_GlobalTheory_HeckeFamilyMatrices_CobDim_const_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory.HeckeFamilyMatrices.CobDim
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution : ∀ (M : ℕ) (Γ : Subgroup SL(2, ℤ)) (w : ℕ), 0 < M → 1 ≤ w →
    CongruenceSubgroup.Gamma M ≤ Γ → Module.finrank ℂ (B1 Γ w) = w + 1 := by
  intro M Γ w hM hw hΓ
  unfold B1
  rw [LinearMap.finrank_range_of_inj, (degreeLTEquiv ℂ (w + 1)).finrank_eq, Module.finrank_fin_fun]
  intro p q hpq
  rw [← sub_eq_zero, ← map_sub] at hpq
  rw [← sub_eq_zero]
  set r := p - q with hr
  have hfix : ∀ γ : Γ, slP w (mat γ) (r : ℂ[X]) = r := by
    intro γ
    have := congrFun hpq γ
    simpa [sub_eq_zero] using this
  have hc := eq_const_of_shift hM r.2 (hfix ⟨upU M, hΓ (upU_mem M)⟩)
  have h0 : (r : ℂ[X]).eval 0 = 0 := by
    apply const_eq_zero hM hw
    rw [← hc]
    exact hfix ⟨loU M, hΓ (loU_mem M)⟩
  ext1
  rw [hc, h0]
  simp
end GlobalTheory.HeckeFamilyMatrices
