-- Prove2me | solution 1 for GroundTheory.Global.exists_bound_schwartzBruhatTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:16:56.888807+00:00
-- url     : https://prove2.me/submissions/2d7b3b74-010e-44ef-b288-f59574192ddd

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Theorems.hex_da.hex_82.Thm_GroundTheory_Global_infiniteZetaBound_nonneg
import Theorems.hex_9a.hex_0d.Thm_GroundTheory_Global_ideleModule_rpow_eq
import Theorems.hex_67.hex_12.Thm_GroundTheory_Global_exists_norm_schwartz_le_prod
import Theorems.hex_59.hex_b7.Thm_GroundTheory_Global_exists_subset_idealFiniteAdeles
import Theorems.hex_5a.hex_4c.Thm_GroundTheory_Global_finiteZetaBound_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding Metric
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (φ : 𝓢(mixedSpace K, ℂ))
    {g : FiniteAdeleRing (𝓞 K) K → ℂ} (hg : g ∈ finiteSchwartzBruhat K) (σ : ℝ) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ L : (FractionalIdeal (𝓞 K)⁰ K)ˣ, 0 ≤ C ∧ 2 * σ + 2 < k ∧
      ∀ x : IdeleGroup K, ‖schwartzBruhatTensor φ g (x : 𝔸[K])‖ * (ideleModule K x : ℝ) ^ σ ≤
        C * (infiniteZetaBound σ k (toInfinite K x) * finiteZetaBound L σ (toFinite K x)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * σ + 2 < k := exists_nat_gt _
  obtain ⟨C₁, hC₁, hφ⟩ := exists_norm_schwartz_le_prod φ k
  obtain ⟨M, hM⟩ := hg.1.continuous.bounded_above_of_compact_support hg.2
  obtain ⟨L, hL⟩ := exists_subset_idealFiniteAdeles hg.2
  refine ⟨C₁ * max M 0, k, L, by positivity, hk, fun x ↦ ?_⟩
  set a := toInfinite K x
  set b := toFinite K x
  have hinf : ‖φ (homeomorphMixedSpace K (x : 𝔸[K]).1)‖ *
      ∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ) ≤ C₁ * infiniteZetaBound σ k a := by
    calc ‖φ (homeomorphMixedSpace K (x : 𝔸[K]).1)‖ *
          ∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ)
        ≤ (C₁ * ∏ w, ((1 + ‖(a : InfiniteAdeleRing K) w‖) ^ k)⁻¹) *
            ∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ) :=
          mul_le_mul_of_nonneg_right (hφ _) (Finset.prod_nonneg fun w _ ↦ by positivity)
      _ = C₁ * infiniteZetaBound σ k a := by
          rw [mul_assoc, ← Finset.prod_mul_distrib, infiniteZetaBound]
          congr 1
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          rw [div_eq_mul_inv, mul_comm]
  have hI := infiniteZetaBound_nonneg σ k a
  unfold schwartzBruhatTensor
  by_cases hb : (b : FiniteAdeleRing (𝓞 K) K) ∈ idealFiniteAdeles L
  · have hfz : finiteZetaBound L σ b = finiteModule (ofFinite b) ^ σ := by
      rw [finiteZetaBound, if_pos hb]
    rw [hfz, ideleModule_rpow_eq, norm_mul]
    have hgM : ‖g (x : 𝔸[K]).2‖ ≤ max M 0 := (hM _).trans (le_max_left _ _)
    have hfm : 0 ≤ finiteModule (ofFinite b) ^ σ := by
      have := finiteModule_pos (ofFinite b)
      positivity
    calc ‖φ (homeomorphMixedSpace K (x : 𝔸[K]).1)‖ * ‖g (x : 𝔸[K]).2‖ *
          ((∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ)) *
            finiteModule (ofFinite b) ^ σ)
        = (‖φ (homeomorphMixedSpace K (x : 𝔸[K]).1)‖ *
            ∏ w, ‖(a : InfiniteAdeleRing K) w‖ ^ ((w.mult : ℝ) * σ)) * ‖g (x : 𝔸[K]).2‖ *
              finiteModule (ofFinite b) ^ σ := by ring
      _ ≤ (C₁ * infiniteZetaBound σ k a) * max M 0 * finiteModule (ofFinite b) ^ σ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hinf hgM (norm_nonneg _) (mul_nonneg hC₁ hI)) hfm
      _ = C₁ * max M 0 * (infiniteZetaBound σ k a * finiteModule (ofFinite b) ^ σ) := by ring
  · have hg0 : g (x : 𝔸[K]).2 = 0 := by
      by_contra h
      exact hb (hL (subset_tsupport g h))
    rw [hg0, mul_zero, norm_zero, zero_mul]
    exact mul_nonneg (by positivity) (mul_nonneg hI (finiteZetaBound_nonneg _ _ _))
end GroundTheory.Global
