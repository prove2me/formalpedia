-- Prove2me | solution 1 for AdaOGD.proposition_3_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:10:26.081552+00:00
-- url     : https://prove2.me/submissions/2212bfbe-56fd-45c4-839a-196b0f35dc07

import Mathlib
import Definitions.hex_a3.hex_2b.Def_AdaOGD_ContinuousGame

set_option autoImplicit false

namespace AO34
open AdaOGD Filter Topology
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The slope of `f` along the segment from `x` to `y` tends to `⟪g, y - x⟫`. -/
lemma slope_tendsto {f : E → ℝ} {g : E} {s : Set E} {x y : E} (hs : Convex ℝ s)
    (hx : x ∈ s) (hy : y ∈ s) (hg : HasGradientWithinAt f g s x) :
    Tendsto (fun t : ℝ => (f (x + t • (y - x)) - f x) / t) (𝓝[>] 0) (𝓝 ⟪g, y - x⟫_ℝ) := by
  rw [hasGradientWithinAt_iff_hasFDerivWithinAt] at hg
  have hL : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    simpa using this
  have hmaps : Set.MapsTo (fun t : ℝ => x + t • (y - x)) (Set.Icc 0 1) s := by
    intro t ht
    have := hs.add_smul_sub_mem hx hy ht
    simpa using this
  have hg' : HasFDerivWithinAt f (InnerProductSpace.toDual ℝ E g) s
      ((fun t : ℝ => x + t • (y - x)) 0) := by simpa using hg
  have hφ := hg'.comp_hasDerivWithinAt (0 : ℝ) hL.hasDerivWithinAt hmaps
  rw [hasDerivWithinAt_iff_tendsto_slope] at hφ
  have hset : Set.Icc (0 : ℝ) 1 \ {0} = Set.Ioc 0 1 := by
    ext t; simp [Set.mem_Ioc]
  rw [hset] at hφ
  have hnhds : 𝓝[Set.Ioc (0 : ℝ) 1] 0 = 𝓝[>] 0 :=
    nhdsWithin_Ioc_eq_nhdsGT zero_lt_one
  rw [hnhds] at hφ
  have heq : (slope ((f ∘ fun t : ℝ => x + t • (y - x))) 0) =
      fun t : ℝ => (f (x + t • (y - x)) - f x) / t := by
    funext t
    rw [slope_def_field]
    simp
  rw [heq] at hφ
  simpa using hφ

lemma eventually_Ioc : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 :=
  Ioc_mem_nhdsGT zero_lt_one

/-- First-order condition at a minimizer. -/
lemma min_inner {f : E → ℝ} {g : E} {s : Set E} {x y : E} (hs : Convex ℝ s)
    (hx : x ∈ s) (hy : y ∈ s) (hg : HasGradientWithinAt f g s x)
    (hmin : ∀ z ∈ s, f x ≤ f z) : 0 ≤ ⟪g, y - x⟫_ℝ := by
  apply ge_of_tendsto (slope_tendsto hs hx hy hg)
  filter_upwards [eventually_Ioc] with t ht
  apply div_nonneg _ ht.1.le
  have hmem : x + t • (y - x) ∈ s := by
    have := hs.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2⟩
    simpa using this
  linarith [hmin _ hmem]

/-- Gradient inequality for a convex function. -/
lemma convex_inner {f : E → ℝ} {g : E} {s : Set E} {x y : E} (hf : ConvexOn ℝ s f)
    (hx : x ∈ s) (hy : y ∈ s) (hg : HasGradientWithinAt f g s x) :
    ⟪g, y - x⟫_ℝ ≤ f y - f x := by
  apply le_of_tendsto (slope_tendsto hf.1 hx hy hg)
  filter_upwards [eventually_Ioc] with t ht
  rw [div_le_iff₀ ht.1]
  have h := hf.2 hx hy (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1.le (by ring)
  have hpt : (1 - t) • x + t • y = x + t • (y - x) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [hpt] at h
  simp only [smul_eq_mul] at h
  linarith

variable {N : ℕ} {d : Fin N → ℕ}

lemma update_self (x : Joint d) (i : Fin N) : update x i (x i) = x := by
  unfold update
  rw [Function.update_eq_self]

lemma update_apply_self (x : Joint d) (i : Fin N) (y : EuclideanSpace ℝ (Fin (d i))) :
    (update x i y) i = y := by
  unfold update
  simp

lemma update_apply_ne (x : Joint d) (i j : Fin N) (h : j ≠ i)
    (y : EuclideanSpace ℝ (Fin (d i))) : (update x i y) j = x j := by
  unfold update
  simp [Function.update_of_ne h]

end AO34

open AdaOGD in
open scoped InnerProductSpace in
theorem solution {N : ℕ} {d : Fin N → ℕ} (G : ContinuousGame d)
    (hconv : ∀ i : Fin N, ∀ x ∈ jointSet G.X, ConvexOn ℝ (G.X i) (fun y => G.u i (update x i y)))
    (xs : Joint d) (hxs : xs ∈ jointSet G.X) :
    IsNash G xs ↔ ∀ x ∈ jointSet G.X, 0 ≤ ⟪x - xs, G.v xs⟫_ℝ := by
  constructor
  · rintro ⟨-, hN⟩ x hx
    rw [PiLp.inner_apply]
    apply Finset.sum_nonneg
    intro i _
    have hg := G.hasGradient xs hxs i
    have := AO34.min_inner (G.convex i) (hxs i) (hx i) hg (fun z hz => by
      have := hN i z hz
      simpa [AO34.update_self] using this)
    rw [real_inner_comm]
    simpa using this
  · intro hVI
    refine ⟨hxs, fun i y hy => ?_⟩
    have hmem : update xs i y ∈ jointSet G.X := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [AO34.update_apply_self]; exact hy
      · rw [AO34.update_apply_ne xs i j hj]; exact hxs j
    have h1 := hVI _ hmem
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at h1
    · have h2 := AO34.convex_inner (hconv i xs hxs) (hxs i) hy (G.hasGradient xs hxs i)
      simp only [AO34.update_self] at h2
      rw [PiLp.sub_apply, AO34.update_apply_self, real_inner_comm] at h1
      linarith
    · intro j _ hj
      rw [PiLp.sub_apply, AO34.update_apply_ne xs i j hj, sub_self, inner_zero_left]
    · intro h; exact absurd (Finset.mem_univ i) h

#print axioms solution
