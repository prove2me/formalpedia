-- Prove2me | solution 1 for PositivityTheory.RgHe3.approximation_of_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:56:54.168799+00:00
-- url     : https://prove2.me/submissions/979540cf-ba74-440f-9c51-7c8812482810

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_aa.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_ApproximationLemma_ApproximationOfSquareIdentity
import Theorems.hex_7a.hex_88.Thm_PositivityTheory_RgHe3_ApproximationSums_sum_sq_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open ApproximationSums
namespace PositivityTheory.RgHe3
theorem _root_.solution : SqId → Approx := by
  intro hSq n ε M _ _ E hE hU c hc F hF hK η f hf
  haveI := hF
  have hPF : F.starProjection η ∈ F := F.starProjection_apply_mem η
  have hbound : ‖η - F.starProjection η‖ ≤ ‖η - f‖ := by
    rw [Submodule.starProjection_minimal (U := F) η]
    exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩ (⟨f, hf⟩ : F)
  refine ⟨F.starProjection η, hPF, hbound, ?_⟩
  set P := F.starProjection η with hPdef
  set u := η - P with hu
  have hKF : ∀ v ∈ F, casimirK ε E v ∈ F := by
    intro v hv
    simp only [casimirK, LinearMap.sum_apply, Module.End.mul_apply]
    refine F.sum_mem (fun a _ => F.sum_mem (fun b hb => ?_))
    have hb' : ε b = ε a := (Finset.mem_filter.1 hb).2
    exact hK a b hb'.symm _ (hK b a hb' v hv)
  have horth : ∀ w ∈ F, ⟪w, u⟫_ℂ = 0 := fun w hw => by
    rw [inner_eq_zero_symm]
    exact Submodule.starProjection_inner_eq_zero (K := F) η w hw
  have hw : 2 • casimirK ε E P - (c : ℂ) • P ∈ F :=
    F.sub_mem (F.nsmul_mem (hKF P hPF) 2) (F.smul_mem _ hPF)
  have hsplit : 2 • casimirK ε E η - (c : ℂ) • η =
      (2 • casimirK ε E u - (c : ℂ) • u) + (2 • casimirK ε E P - (c : ℂ) • P) := by
    have he : η = u + P := by simp [hu]
    conv_lhs => rw [he]
    rw [map_add, smul_add, smul_add]
    abel
  have hkey : (∑ a, ∑ b, ‖E a b u‖ ^ 2) = (⟪2 • casimirK ε E η - (c : ℂ) • η, u⟫_ℂ).re := by
    rw [sum_sq_eq hSq hE hU u, hsplit, inner_add_left, horth _ hw, add_zero, inner_sub_left,
      two_nsmul, inner_add_left, hc u, Complex.sub_re, Complex.add_re]
    ring
  rw [hkey]
  refine le_trans (Complex.re_le_norm _) (le_trans (norm_inner_le_norm _ _) ?_)
  gcongr
  exact le_of_eq (by simp only [two_smul, two_nsmul])
end PositivityTheory.RgHe3
