-- Prove2me | solution 1 for FiniteEnergyPlane.exists_gradNorm_le_near_boundary
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T19:57:46.680623+00:00
-- url     : https://prove2.me/submissions/9ae02011-73e9-474c-982e-cd828723a46c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_36.hex_d5.Thm_FiniteEnergyPlane_exists_blowup_points_within
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_fb.hex_9b.Thm_FiniteEnergyPlane_false_of_blowup_at_boundary_scale
import Theorems.hex_49.hex_36.Thm_FiniteEnergyPlane_false_of_blowup_near_boundary_at_interior_scale



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Glue for HWZ (1995), Theorem 2.1. -/
theorem gbn_main (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃) :
    ∃ ε > 0, ∃ M : ℝ, ∀ (u : ℂ → V 1) (c : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ K u →
      HasDiskBoundary e z₀ K u c → SameLeaf e (c 0) q₁ → SameLeaf e (c (1 / 4)) q₂ →
      SameLeaf e (c (1 / 2)) q₃ →
      ∀ z : ℂ, 1 - ε < ‖z‖ → ‖z‖ < 1 → gradNorm H u z ≤ M := by
  classical
  by_contra hcon
  push_neg at hcon
  choose u c hu hc hc₁ hc₂ hc₃ z hz1 hz2 hz using
    fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity) k
  set Ω : Set ℂ := closedBall (0 : ℂ) 1 with hΩ
  obtain ⟨-, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hud : UniqueDiffOn ℝ Ω :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, by simp⟩)
  have hus : ∀ k, ContDiffOn ℝ ∞ (u k) Ω := fun k => by
    have h := (hu k).1.2.1
    simpa [hΩ] using h
  have hu0 : ∀ k, ∀ y ∈ Ω, u k y ≠ 0 := fun k y hy => (hu k).1.2.2.1 y (by simpa [hΩ] using hy)
  set G : ℕ → ℂ → ℝ := fun k x => ‖fderivWithin ℝ (fun z => aCoord H (u k z)) Ω x‖ +
    ‖fderivWithin ℝ (fun z => proj H (u k z)) Ω x‖ with hGdef
  have hGc : ∀ k, ContinuousOn (G k) Ω := fun k =>
    ((haCs.comp (hus k) (fun z hz => hu0 k z hz)).continuousOn_fderivWithin hud (by simp)).norm.add
      ((hprojs.comp (hus k) (fun z hz => hu0 k z hz)).continuousOn_fderivWithin hud (by simp)).norm
  have hG0 : ∀ k x, 0 ≤ G k x := fun k x => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hGeq : ∀ k, ∀ x ∈ ball (0 : ℂ) 1, G k x = gradNorm H (u k) x := by
    intro k x hx
    have hn : Ω ∈ 𝓝 x := Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
    simp only [hGdef, gradNorm, fderivWithin_of_mem_nhds hn]
  have hzb : ∀ k, z k ∈ ball (0 : ℂ) 1 := fun k => mem_ball_zero_iff.2 (hz2 k)
  have hzΩ : ∀ k, z k ∈ Ω := fun k => ball_subset_closedBall (hzb k)
  have hFc : ∀ k : ℕ, IsClosed ((fun _ : ℕ => Ω) k) := fun _ => isClosed_closedBall
  have hgc : ∀ k, ContinuousOn (G k) (closedBall (z k) 1 ∩ (fun _ : ℕ => Ω) k) := fun k =>
    (hGc k).mono Set.inter_subset_right
  have hGz : ∀ k, G k (z k) = gradNorm H (u k) (z k) := fun k => hGeq k _ (hzb k)
  have hpos : ∀ k, 0 < G k (z k) := fun k => by
    rw [hGz]; exact lt_of_le_of_lt (Nat.cast_nonneg k) (hz k)
  have hblow : Tendsto (fun k => G k (z k)) atTop atTop := by
    simp only [hGz]
    exact tendsto_atTop_mono (fun k => (hz k).le) tendsto_natCast_atTop_atTop
  obtain ⟨ζ, ε, hε, hε0, hεR, hzζ, hRpos, hζΩ, -, hdbl⟩ :=
    exists_blowup_points_within G (fun _ => Ω) z 1 one_pos hFc hzΩ hgc hG0 hpos hblow
  set R : ℕ → ℝ := fun k => G k (ζ k) with hRdef
  -- the local doubling bound, read on the open disk
  have hloc : ∀ k, ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ k‖ ≤ ε k → gradNorm H (u k) y ≤ 2 * R k := by
    intro k y hy hyd
    rw [← hGeq k y hy]
    exact hdbl k y ⟨by rw [mem_closedBall, dist_eq_norm]; exact hyd, ball_subset_closedBall hy⟩
  -- interior points of definite gradient next to `ζ k`
  have hcont : ∀ k, ∃ δ > 0, ∀ y ∈ Ω, dist y (ζ k) < δ → R k / 2 < G k y := by
    intro k
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hGc k _ (hζΩ k)) (R k / 2)
      (by have := hRpos k; simp only [hRdef] at this ⊢; linarith)
    refine ⟨δ, hδ, fun y hy hyd => ?_⟩
    have := h hy hyd
    rw [Real.dist_eq, abs_lt] at this
    simp only [hRdef] at this ⊢
    linarith [this.1]
  choose δ hδ hδG using hcont
  set η : ℕ → ℝ := fun k => min (min (δ k / 2) (1 / R k)) 1 with hη
  have hηpos : ∀ k, 0 < η k := fun k =>
    lt_min (lt_min (by linarith [hδ k]) (one_div_pos.2 (hRpos k))) one_pos
  have hη1 : ∀ k, η k ≤ 1 := fun k => min_le_right _ _
  set p : ℕ → ℂ := fun k => ((1 - η k : ℝ) : ℂ) * ζ k with hpdef
  have hζn : ∀ k, ‖ζ k‖ ≤ 1 := fun k => mem_closedBall_zero_iff.1 (hζΩ k)
  have hpζ : ∀ k, ‖p k - ζ k‖ ≤ η k := by
    intro k
    have : p k - ζ k = ((-η k : ℝ) : ℂ) * ζ k := by
      simp only [hpdef]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (hηpos k)]
    exact mul_le_of_le_one_right (hηpos k).le (hζn k)
  have hpb : ∀ k, p k ∈ ball (0 : ℂ) 1 := by
    intro k
    rw [mem_ball_zero_iff, hpdef]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hη1 k])]
    calc (1 - η k) * ‖ζ k‖ ≤ (1 - η k) * 1 :=
          mul_le_mul_of_nonneg_left (hζn k) (by linarith [hη1 k])
      _ < 1 := by linarith [hηpos k]
  have hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ζ k‖ * R k ≤ 1 := by
    intro k
    refine ⟨hpb k, ?_⟩
    have h1 : η k ≤ 1 / R k := (min_le_left _ _).trans (min_le_right _ _)
    have hR := hRpos k
    calc ‖p k - ζ k‖ * R k ≤ η k * R k := mul_le_mul_of_nonneg_right (hpζ k) hR.le
      _ ≤ 1 / R k * R k := mul_le_mul_of_nonneg_right h1 hR.le
      _ = 1 := by rw [one_div, inv_mul_cancel₀ hR.ne']
  have hpR : ∀ k, R k ≤ 2 * gradNorm H (u k) (p k) := by
    intro k
    rw [← hGeq k _ (hpb k)]
    have hd : dist (p k) (ζ k) < δ k := by
      rw [dist_eq_norm]
      have := (min_le_left _ _ : min (δ k / 2) (1 / R k) ≤ δ k / 2)
      have h2 : η k ≤ δ k / 2 := (min_le_left _ _).trans this
      linarith [hpζ k, hδ k]
    have := hδG k (p k) (ball_subset_closedBall (hpb k)) hd
    linarith
  -- `|ζ k| → 1`
  have hz1' : Tendsto (fun k => ‖z k‖) atTop (𝓝 1) := by
    have hb : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds
      (fun k => (hz1 k).le) (fun k => (hz2 k).le)
  have hζ1 : Tendsto (fun k => ‖ζ k‖) atTop (𝓝 1) := by
    have hd : Tendsto (fun k => ‖z k‖ - ‖z k - ζ k‖) atTop (𝓝 1) := by
      simpa using hz1'.sub hzζ
    have hu' : Tendsto (fun k => ‖z k‖ + ‖z k - ζ k‖) atTop (𝓝 1) := by
      simpa using hz1'.add hzζ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hd hu' (fun k => ?_) (fun k => ?_)
    · have := norm_sub_norm_le (z k) (z k - ζ k)
      rw [sub_sub_cancel] at this; linarith
    · have := norm_sub_le (z k) (z k - ζ k)
      rw [sub_sub_cancel] at this; linarith
  by_cases hcase : ∃ D : ℝ, ∃ᶠ k in atTop, (1 - ‖ζ k‖) * R k ≤ D
  · obtain ⟨D, hD⟩ := hcase
    obtain ⟨φ, hφ, hφD⟩ := Filter.extraction_of_frequently_atTop hD
    have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
    exact false_of_blowup_at_boundary_scale H hH J hJ P e z₀ he K hK hK₁ hK₀ q₁ q₂ q₃ hq₁ hq₂ hq₃
      h₁₂ h₂₃ h₁₃ (fun j => u (φ j)) (fun j => c (φ j)) (fun j => hu (φ j)) (fun j => hc (φ j))
      (fun j => hc₁ (φ j)) (fun j => hc₂ (φ j)) (fun j => hc₃ (φ j)) (fun j => ζ (φ j))
      (fun j => hζΩ (φ j)) (fun j => R (φ j)) (fun j => ε (φ j)) (fun j => hε (φ j))
      (hε0.comp hφt) (hεR.comp hφt) (fun j => hloc (φ j)) (fun j => p (φ j)) (fun j => hp (φ j))
      (fun j => hpR (φ j)) D hφD
  · push_neg at hcase
    have hint : Tendsto (fun k => (1 - ‖ζ k‖) * R k) atTop atTop :=
      tendsto_atTop.2 fun D => (hcase D).mono fun k hk => hk.le
    exact false_of_blowup_near_boundary_at_interior_scale H hH J hJ P e z₀ he K hK hK₁ hK₀
      q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃ u c hu hc hc₁ hc₂ hc₃ ζ hζΩ hζ1 R ε hε hε0 hεR hloc p hp
      hpR hint

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃) :
    ∃ ε > 0, ∃ M : ℝ, ∀ (u : ℂ → V 1) (c : ℝ → ℂ), IsEmbeddedHoloDisk H J e z₀ K u →
      HasDiskBoundary e z₀ K u c → SameLeaf e (c 0) q₁ → SameLeaf e (c (1 / 4)) q₂ →
      SameLeaf e (c (1 / 2)) q₃ →
      ∀ z : ℂ, 1 - ε < ‖z‖ → ‖z‖ < 1 → gradNorm H u z ≤ M :=
  gbn_main H hH J hJ P e z₀ he K hK hK₁ hK₀ q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃
