-- Prove2me | solution 1 for ALCS.continuousOn_Phi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:06.484974+00:00
-- url     : https://prove2.me/submissions/2af74182-e1a7-438a-b2fa-c69bfc0ee6a5

module
public import Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
public import Definitions.hex_dd.hex_f7.Def_ALCS_ContinuityLinfty
public import Theorems.hex_bc.hex_b5.Thm_ALCS_small_Phi
public import Theorems.hex_7a.hex_99.Thm_ALCS_Phi_zero
public import Theorems.hex_3e.hex_dc.Thm_ALCS_exists_shift
public import Theorems.hex_c0.hex_0b.Thm_ALCS_norm_three_terms_le
public import Theorems.hex_f1.hex_83.Thm_C0Semigroup_continuousOn_orbit


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
open ALCS
namespace ALCS
theorem _root_.solution [CompleteSpace X] [CompleteSpace U] (S : ALCS 𝕜 X U ∞)
    (u : Lp U ∞ muPlus) :
    ContinuousOn (fun t => S.Φ t u) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  rw [Set.mem_Ici] at ht₀
  rcases ht₀.eq_or_lt with h0 | hpos
  · -- continuity at `t₀ = 0`: `‖Φ t u‖ ≤ κ(t) ‖u‖ → 0`
    subst h0
    obtain ⟨η, hη, hsmall⟩ := S.small_Phi u ε hε
    refine ⟨η, hη, fun t ht hdist => ?_⟩
    rw [Set.mem_Ici] at ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht] at hdist
    show dist (S.Φ t u) (S.Φ 0 u) < ε
    rw [S.Phi_zero, zero_apply, dist_zero_right]
    exact hsmall t ht hdist u le_rfl
  · -- continuity at `t₀ > 0`
    -- `‖Φ r v‖ < ε / 4` for `r ∈ [0, η)` and `‖v‖ ≤ ‖u‖`
    obtain ⟨η, hη, hsmall⟩ := S.small_Phi u (ε / 4) (by positivity)
    -- `0 < δ < t₀` and `2 δ < η`
    obtain ⟨δ, hδpos, hδt, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ t₀ / 2 ∧ δ ≤ η / 3 :=
      ⟨min (t₀ / 2) (η / 3), lt_min (by linarith) (by linarith), min_le_left _ _,
        min_le_right _ _⟩
    -- `t₁ := t₀ - δ`, `u₁ := u (t₁ + ·)` and `y := Φ t₁ u`
    have ht₁ : 0 ≤ t₀ - δ := by linarith
    obtain ⟨u₁, hu₁, hcat⟩ := exists_shift (t₀ - δ) ht₁ u
    obtain ⟨y, hy⟩ : ∃ y : X, y = S.Φ (t₀ - δ) u := ⟨_, rfl⟩
    -- composition: `Φ (t₁ + r) u = T r y + Φ r u₁`
    have hcomp : ∀ r, 0 ≤ r → S.Φ (t₀ - δ + r) u = S.T r y + S.Φ r u₁ := by
      intro r hr
      rw [hy]
      exact S.composition (t₀ - δ) r ht₁ hr u u₁ u hcat
    -- in particular `Φ t₀ u = T δ y + Φ δ u₁`
    have e₀ : S.Φ t₀ u = S.T δ y + S.Φ δ u₁ := by
      have h := hcomp δ hδpos.le
      rwa [sub_add_cancel] at h
    -- continuity of `s ↦ T s y` at `s = δ`
    obtain ⟨δ', hδ', horbit⟩ := Metric.continuousOn_iff.1
      (S.toC0Semigroup.continuousOn_orbit y) δ (Set.mem_Ici.2 hδpos.le) (ε / 2) (by positivity)
    refine ⟨min δ δ', lt_min hδpos hδ', fun t _ hdist => ?_⟩
    -- write `t = t₁ + r`, with `|r - δ| = |t - t₀|`
    obtain ⟨r, rfl⟩ : ∃ r, t = t₀ - δ + r := ⟨t - (t₀ - δ), by ring⟩
    rw [Real.dist_eq, show t₀ - δ + r - t₀ = r - δ by ring] at hdist
    have hd1 : |r - δ| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hd2 : |r - δ| < δ' := lt_of_lt_of_le hdist (min_le_right _ _)
    obtain ⟨hr1, hr2⟩ := abs_lt.1 hd1
    have hr : 0 ≤ r := by linarith
    -- the three terms
    have h1 : ‖S.T r y - S.T δ y‖ < ε / 2 := by
      have h := horbit r (Set.mem_Ici.2 hr) (by rw [Real.dist_eq]; exact hd2)
      rwa [dist_eq_norm] at h
    have h2 : ‖S.Φ r u₁‖ < ε / 4 := hsmall r hr (by linarith) u₁ hu₁
    have h3 : ‖S.Φ δ u₁‖ < ε / 4 := hsmall δ hδpos.le (by linarith) u₁ hu₁
    -- conclusion
    show dist (S.Φ (t₀ - δ + r) u) (S.Φ t₀ u) < ε
    rw [dist_eq_norm, hcomp r hr, e₀]
    have h4 := norm_three_terms_le (S.T r y) (S.Φ r u₁) (S.T δ y) (S.Φ δ u₁)
    linarith
end ALCS
