-- Prove2me | solution 1 for sub_le_integral_of_rderiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:19:38.974778+00:00
-- url     : https://prove2.me/submissions/705a4da0-1aaf-4407-8a42-4b4b1eb6d5f3

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
theorem _root_.solution {f f' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hg : ContinuousOn g (Icc a b)) (hle : ∀ x ∈ Ico a b, f' x ≤ g x) :
    f b - f a ≤ ∫ t in a..b, g t := by
  set G : ℝ → ℝ := fun t => g (projIcc a b hab t)
  have hGc : Continuous G := hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun t => Subtype.mem _)
  have hGeq : ∀ t ∈ Icc a b, G t = g t := fun t ht => by simp [G, projIcc_of_mem hab ht]
  set B : ℝ → ℝ := fun t => f a + ∫ τ in a..t, G τ
  have hB : ∀ t, HasDerivAt B (G t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt).const_add _
  have key := image_le_of_deriv_right_le_deriv_boundary hf hf' (B := B) (B' := G)
    (by simp [B]) (fun t _ => (hB t).continuousAt.continuousWithinAt)
    (fun t _ => (hB t).hasDerivWithinAt)
    (fun t ht => by rw [hGeq t (Ico_subset_Icc_self ht)]; exact hle t ht)
    (right_mem_Icc.2 hab)
  have : ∫ τ in a..b, G τ = ∫ τ in a..b, g τ :=
    intervalIntegral.integral_congr fun t ht => hGeq t (by rwa [uIcc_of_le hab] at ht)
  simp only [B] at key
  linarith
