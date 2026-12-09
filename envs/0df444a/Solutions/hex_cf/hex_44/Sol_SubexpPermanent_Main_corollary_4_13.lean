-- Prove2me | solution 1 for SubexpPermanent.Main.corollary_4_13
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-09T11:51:09.921268+00:00
-- url     : https://prove2.me/submissions/f3a5fe4c-c438-4b2c-953f-4a71baaf70b1

import Mathlib
import Definitions.hex_57.hex_e2.Def_SubexpPermanent_Main_Subgradient

namespace SPAux

open SubexpPermanent.Main

set_option maxHeartbeats 1000000 in
lemma proj_nonexp {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (hKcv : Convex ℝ K)
    {y p z : EuclideanSpace ℝ (Fin m)} (hz : z ∈ K) (hproj : IsEuclidProj K y p) :
    ‖p - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
  obtain ⟨hpK, hpmin⟩ := hproj
  haveI : Nonempty K := ⟨⟨p, hpK⟩⟩
  have hbdd : BddBelow (Set.range (fun w : K => ‖y - (w : EuclideanSpace ℝ (Fin m))‖)) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩
  have hiInf : ‖y - p‖ = ⨅ w : K, ‖y - (w : EuclideanSpace ℝ (Fin m))‖ := by
    apply le_antisymm
    · apply le_ciInf
      intro w
      have := hpmin w.1 w.2
      rwa [dist_eq_norm, dist_eq_norm] at this
    · exact ciInf_le hbdd ⟨p, hpK⟩
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hKcv hpK).mp hiInf
  have hz0 : inner ℝ (y - p) (z - p) ≤ 0 := hvar z hz
  have hge : 0 ≤ inner ℝ (y - p) (p - z) := by
    have he : inner ℝ (y - p) (p - z) = - inner ℝ (y - p) (z - p) := by
      rw [← inner_neg_right]; congr 1; abel
    rw [he]; linarith
  have expand : ‖y - z‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * inner ℝ (y - p) (p - z) + ‖p - z‖ ^ 2 := by
    rw [show y - z = (y - p) + (p - z) from by abel, norm_add_sq_real]
  nlinarith [sq_nonneg ‖y - p‖, hge]

end SPAux

open SubexpPermanent.Main

theorem solution {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (hKne : K.Nonempty)
    (hKc : IsCompact K) (hKcv : Convex ℝ K) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ConvexOn ℝ Set.univ f) (z : EuclideanSpace ℝ (Fin m)) (hz : z ∈ K)
    (T : ℕ) (hT : 1 ≤ T) (α : ℝ) (hα : 0 < α) (G r : ℝ) (hG : 0 ≤ G) (hr : 0 ≤ r)
    (x h : ℕ → EuclideanSpace ℝ (Fin m)) (hxK : ∀ t ≤ T, x t ∈ K)
    (hstep : ∀ t < T,
      ‖h t‖ ≤ G ∧
      f (x t) + inner ℝ (h t) (z - x t) - r ≤ f z ∧
      IsEuclidProj K (x t - α • h t) (x (t + 1))) :
    f ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t) - f z ≤
      ‖x 0 - z‖ ^ 2 / (2 * α * T) + α * G ^ 2 / 2 + r := by
  classical
  have hTpos : 0 < (T : ℝ) := by exact_mod_cast hT
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  have hαne : α ≠ 0 := ne_of_gt hα
  set S := ∑ t ∈ Finset.range T, f (x t) with hS
  have perstep : ∀ t, t < T →
      2 * α * (f (x t) - f z) ≤ ‖x t - z‖ ^ 2 - ‖x (t + 1) - z‖ ^ 2 + (2 * α * r + α ^ 2 * G ^ 2) := by
    intro t ht
    obtain ⟨hhG, hfb, hpr⟩ := hstep t ht
    have hne : ‖x (t + 1) - z‖ ^ 2 ≤ ‖(x t - α • h t) - z‖ ^ 2 := SPAux.proj_nonexp hKcv hz hpr
    have hexp : ‖(x t - α • h t) - z‖ ^ 2
        = ‖x t - z‖ ^ 2 - 2 * α * (inner ℝ (x t - z) (h t)) + α ^ 2 * ‖h t‖ ^ 2 := by
      rw [show (x t - α • h t) - z = (x t - z) - α • h t from by abel, norm_sub_sq_real,
        inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hexp] at hne
    have hinner : f (x t) - f z - r ≤ inner ℝ (x t - z) (h t) := by
      have hzx : (z - x t) = -(x t - z) := by abel
      have hsym : (inner ℝ (h t) (z - x t) : ℝ) = - inner ℝ (x t - z) (h t) := by
        rw [hzx, inner_neg_right, real_inner_comm (h t) (x t - z)]
      rw [hsym] at hfb; linarith
    have hhG2 : ‖h t‖ ^ 2 ≤ G ^ 2 := by nlinarith [norm_nonneg (h t)]
    nlinarith [hne, mul_le_mul_of_nonneg_left hinner (show (0:ℝ) ≤ 2 * α by positivity),
      mul_le_mul_of_nonneg_left hhG2 (show (0:ℝ) ≤ α ^ 2 by positivity)]
  have hsum : 2 * α * (S - (T : ℝ) * f z) ≤ ‖x 0 - z‖ ^ 2 + (T : ℝ) * (2 * α * r + α ^ 2 * G ^ 2) := by
    have h1 : ∑ t ∈ Finset.range T, 2 * α * (f (x t) - f z)
        ≤ ∑ t ∈ Finset.range T, (‖x t - z‖ ^ 2 - ‖x (t + 1) - z‖ ^ 2 + (2 * α * r + α ^ 2 * G ^ 2)) :=
      Finset.sum_le_sum (fun t ht => perstep t (Finset.mem_range.mp ht))
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun t => ‖x t - z‖ ^ 2) T,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hlhs : ∑ t ∈ Finset.range T, 2 * α * (f (x t) - f z)
        = 2 * α * (S - (T : ℝ) * f z) := by
      rw [hS, Finset.sum_congr rfl (fun t _ => by ring :
        ∀ t ∈ Finset.range T, 2 * α * (f (x t) - f z) = 2 * α * f (x t) - 2 * α * f z),
        Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hlhs] at h1
    have hdT : 0 ≤ ‖x T - z‖ ^ 2 := by positivity
    linarith
  have hjensen : f ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t) ≤ (T : ℝ)⁻¹ * S := by
    have hconv := hf.map_sum_le (t := Finset.range T) (w := fun _ => (T : ℝ)⁻¹)
      (p := fun t => x t) (fun i _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp)
      (fun i _ => Set.mem_univ _)
    rw [← Finset.smul_sum] at hconv
    exact le_trans hconv (le_of_eq (by rw [hS, ← Finset.smul_sum, smul_eq_mul]))
  have hfinal : (T : ℝ)⁻¹ * S - f z ≤ ‖x 0 - z‖ ^ 2 / (2 * α * T) + α * G ^ 2 / 2 + r := by
    rw [← sub_nonneg]
    have key : (‖x 0 - z‖ ^ 2 / (2 * α * T) + α * G ^ 2 / 2 + r) - ((T : ℝ)⁻¹ * S - f z)
        = (‖x 0 - z‖ ^ 2 + (T : ℝ) * (2 * α * r + α ^ 2 * G ^ 2) - 2 * α * (S - (T : ℝ) * f z))
          / (2 * α * T) := by
      field_simp
      ring
    rw [key]
    apply div_nonneg _ (by positivity)
    linarith [hsum]
  calc f ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, x t) - f z
      ≤ (T : ℝ)⁻¹ * S - f z := by linarith [hjensen]
    _ ≤ _ := hfinal
