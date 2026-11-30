-- Prove2me | solution 1 for Arxivcond_mat_0107384.closedBall_inradius_subset_regularPolygon
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T13:34:17.701063+00:00
-- url     : https://prove2.me/submissions/c3d0d3b4-7d8e-4cae-8e14-71473b42932c

import Mathlib
import Definitions.hex_13.hex_19.Def_Arxivcond_mat_0107384_Basic
open Arxivcond_mat_0107384 Real
lemma sum_cos_sin_zero (θ : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    (∑ j ∈ Finset.range n, Real.cos (θ + 2 * π * j / n)) = 0 ∧
    (∑ j ∈ Finset.range n, Real.sin (θ + 2 * π * j / n)) = 0 := by
  set h := 2 * π / n with hh
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hs : Real.sin (h / 2) ≠ 0 := by
    apply (Real.sin_pos_of_pos_of_lt_pi _ _).ne'
    · rw [hh]; positivity
    · rw [hh]; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hnh : (n : ℝ) * h = 2 * π := by rw [hh]; field_simp
  have eq : ∀ j : ℕ, θ + 2 * π * j / n = θ + j * h := fun j => by rw [hh]; ring
  simp only [eq]
  constructor
  · have tel : ∀ j : ℕ, Real.cos (θ + j * h) =
        (Real.sin (θ + (j + 1 : ℕ) * h - h / 2) - Real.sin (θ + j * h - h / 2)) / (2 * Real.sin (h / 2)) := by
      intro j
      rw [eq_div_iff (by simpa using hs)]
      push_cast
      have : θ + ((j:ℝ) + 1) * h - h / 2 = (θ + j * h) + h / 2 := by ring
      rw [this, show θ + (j:ℝ) * h - h / 2 = (θ + j * h) - h / 2 by ring, Real.sin_add, Real.sin_sub]
      ring
    simp only [tel, ← Finset.sum_div]
    rw [Finset.sum_range_sub (fun j : ℕ => Real.sin (θ + j * h - h / 2))]
    have : θ + (n : ℝ) * h - h / 2 = (θ - h / 2) + ((1 : ℤ) : ℝ) * (2 * π) := by rw [hnh]; push_cast; ring
    simp [this]
  · have tel : ∀ j : ℕ, Real.sin (θ + j * h) =
        (Real.cos (θ + j * h - h / 2) - Real.cos (θ + (j + 1 : ℕ) * h - h / 2)) / (2 * Real.sin (h / 2)) := by
      intro j
      rw [eq_div_iff (by simpa using hs)]
      push_cast
      have : θ + ((j:ℝ) + 1) * h - h / 2 = (θ + j * h) + h / 2 := by ring
      rw [this, show θ + (j:ℝ) * h - h / 2 = (θ + j * h) - h / 2 by ring, Real.cos_add, Real.cos_sub]
      ring
    simp only [tel, ← Finset.sum_div]
    rw [show (∑ j ∈ Finset.range n, (Real.cos (θ + j * h - h / 2) - Real.cos (θ + (j + 1 : ℕ) * h - h / 2)))
        = -(∑ j ∈ Finset.range n, (Real.cos (θ + (j + 1 : ℕ) * h - h / 2) - Real.cos (θ + j * h - h / 2))) by
          rw [← Finset.sum_neg_distrib]; congr 1; ext; ring]
    rw [Finset.sum_range_sub (fun j : ℕ => Real.cos (θ + j * h - h / 2))]
    have : θ + (n : ℝ) * h - h / 2 = (θ - h / 2) + ((1 : ℤ) : ℝ) * (2 * π) := by rw [hnh]; push_cast; ring
    simp [this]

lemma centre_mem (c : Plane) (θ r : ℝ) (n : ℕ) (hn : 2 ≤ n) : c ∈ regularPolygon n c r θ := by
  obtain ⟨h1, h2⟩ := sum_cos_sin_zero θ n hn
  have hnpos : (0 : ℝ) < n := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                                 linarith
  have key : (∑ k : Fin n, (1 / (n : ℝ)) • polygonVertex n c r θ k) = c := by
    ext i
    fin_cases i
    · simp [polygonVertex, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => Real.cos (θ + 2 * π * j / n)) n, h1]
      field_simp; ring
    · simp [polygonVertex, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun j => Real.sin (θ + 2 * π * j / n)) n, h2]
      field_simp; ring
  have hm := (convex_convexHull ℝ (Set.range (polygonVertex n c r θ))).sum_mem
    (t := Finset.univ) (w := fun _ => 1 / (n : ℝ)) (z := polygonVertex n c r θ)
    (fun _ _ => by positivity) (by simp; field_simp) (fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩)
  rw [key] at hm; exact hm

lemma vertex_int (c : Plane) (θ r : ℝ) (n : ℕ) (hn : 0 < n) (m : ℤ) :
    ∃ k : Fin n, polygonVertex n c r θ k =
      c + r • !₂[Real.cos (θ + m * (2 * π / n)), Real.sin (θ + m * (2 * π / n))] := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hnz
  have h1 : m % (n : ℤ) < n := Int.emod_lt_of_pos m (by exact_mod_cast hn)
  refine ⟨⟨(m % (n : ℤ)).toNat, by omega⟩, ?_⟩
  have hk : (((m % (n : ℤ)).toNat : ℕ) : ℝ) = ((m % (n : ℤ) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  have hdiv : m % (n : ℤ) = m - n * (m / n) := by rw [Int.emod_def]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ang : θ + 2 * π * (((m % (n : ℤ)).toNat : ℕ) : ℝ) / n =
      θ + m * (2 * π / n) - ((m / (n : ℤ) : ℤ) : ℝ) * (2 * π) := by
    rw [hk, hdiv]; push_cast; field_simp; ring
  simp only [polygonVertex, ang, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

lemma trig_e1 (a β : ℝ) : Real.sin (2 * a - β) + Real.sin β = 2 * Real.sin a * Real.cos (a - β) := by
  rw [Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul, Real.cos_sub]
  linear_combination (-2 * Real.sin β) * Real.sin_sq_add_cos_sq a

lemma trig_cos (ρ α β h : ℝ) : ρ * Real.cos (α + β) * Real.sin h =
    ρ * Real.sin (h - β) * Real.cos α + ρ * Real.sin β * Real.cos (α + h) := by
  rw [Real.cos_add, Real.cos_add, Real.sin_sub]; ring

lemma trig_sin (ρ α β h : ℝ) : ρ * Real.sin (α + β) * Real.sin h =
    ρ * Real.sin (h - β) * Real.sin α + ρ * Real.sin β * Real.sin (α + h) := by
  rw [Real.sin_add, Real.sin_add, Real.sin_sub]; ring

theorem inball (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    Metric.closedBall c (r * Real.cos (π / n)) ⊆ regularPolygon n c r θ := by
  intro x hx
  rcases hr.eq_or_lt with hr0 | hrpos
  · subst hr0
    rw [zero_mul, Metric.closedBall_zero, Set.mem_singleton_iff] at hx
    rw [hx]; exact centre_mem c θ 0 n (by omega)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set a := π / n with ha
  set h := 2 * π / n with hh
  have hha : h = 2 * a := by rw [hh, ha]; ring
  have hapos : 0 < a := by positivity
  have hale : a ≤ π / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn'
  have hhpos : 0 < h := by rw [hha]; linarith
  have hsinh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hhpos (by rw [hha]; linarith [Real.pi_pos])
  have hsina : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi hapos.le (by linarith [Real.pi_pos])
  -- polar coordinates of x - c
  set z : ℂ := ⟨x 0 - c 0, x 1 - c 1⟩ with hz
  set ρ := ‖z‖ with hρ
  set φ := Complex.arg z with hφ
  have hx0 : x 0 - c 0 = ρ * Real.cos φ := (Complex.norm_mul_cos_arg z).symm
  have hx1 : x 1 - c 1 = ρ * Real.sin φ := (Complex.norm_mul_sin_arg z).symm
  have hρle : ρ ≤ r * Real.cos a := by
    have : ρ = dist x c := by
      rw [hρ, Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.dist_eq]
      simp [Fin.sum_univ_two, Real.dist_eq, sq_abs, hz]
    rw [this]; exact Metric.mem_closedBall.mp hx
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  -- sector
  set m : ℤ := ⌊(φ - θ) / h⌋ with hm
  set β := φ - θ - m * h with hβ
  have hβ0 : 0 ≤ β := by
    have := Int.floor_le ((φ - θ) / h)
    rw [hβ, sub_nonneg]; rw [le_div_iff₀ hhpos] at this; linarith
  have hβh : β < h := by
    have := Int.lt_floor_add_one ((φ - θ) / h)
    rw [div_lt_iff₀ hhpos] at this; rw [hβ]; rw [← hm] at this; nlinarith
  obtain ⟨k, hk⟩ := vertex_int c θ r n (by omega) m
  obtain ⟨k', hk'⟩ := vertex_int c θ r n (by omega) (m + 1)
  set α := θ + m * h with hα
  have hφα : φ = α + β := by rw [hβ, hα]; ring
  have hα' : θ + ((m + 1 : ℤ) : ℝ) * h = α + h := by rw [hα]; push_cast; ring
  rw [← hh] at hk'
  rw [hα'] at hk'
  set s := ρ * Real.sin (h - β) / (r * Real.sin h) with hs
  set t := ρ * Real.sin β / (r * Real.sin h) with ht
  have hs0 : 0 ≤ s := by
    apply div_nonneg (mul_nonneg hρ0 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by rw [hha] at hβh ⊢; linarith [Real.pi_pos]))) (by positivity)
  have ht0 : 0 ≤ t := by
    apply div_nonneg (mul_nonneg hρ0 (Real.sin_nonneg_of_nonneg_of_le_pi hβ0
      (by rw [hha] at hβh; linarith [Real.pi_pos]))) (by positivity)
  have hst : s + t ≤ 1 := by
    rw [hs, ht, ← add_div, div_le_one (by positivity), ← mul_add]
    have e1 : Real.sin (h - β) + Real.sin β = 2 * Real.sin a * Real.cos (a - β) := by
      rw [hha]; exact trig_e1 a β
    have e2 : Real.sin h = 2 * Real.sin a * Real.cos a := by rw [hha, Real.sin_two_mul]
    rw [e1, e2]
    have hc : Real.cos (a - β) ≤ 1 := Real.cos_le_one _
    have : ρ * Real.cos (a - β) ≤ r * Real.cos a := by nlinarith
    nlinarith
  -- convex combination
  have hmem := (convex_convexHull ℝ (Set.range (polygonVertex n c r θ))).sum_mem
    (t := Finset.univ) (w := ![1 - s - t, s, t]) (z := ![c, polygonVertex n c r θ k, polygonVertex n c r θ k'])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; fin_cases i
        · exact centre_mem c θ r n (by omega)
        · exact subset_convexHull ℝ _ ⟨k, rfl⟩
        · exact subset_convexHull ℝ _ ⟨k', rfl⟩)
  have hsr : s * r = ρ * Real.sin (h - β) / Real.sin h := by rw [hs]; field_simp
  have htr : t * r = ρ * Real.sin β / Real.sin h := by rw [ht]; field_simp
  unfold regularPolygon
  convert hmem using 1
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simp [Fin.sum_univ_three, hk, hk']
    have : x 0 = c 0 + ρ * Real.cos (α + β) := by rw [← hφα]; linarith
    rw [this]
    have key : ρ * Real.cos (α + β) = s * r * Real.cos α + t * r * Real.cos (α + h) := by
      rw [hsr, htr, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hsinh.ne']
      exact trig_cos ρ α β h
    linear_combination key
  · simp [Fin.sum_univ_three, hk, hk']
    have : x 1 = c 1 + ρ * Real.sin (α + β) := by rw [← hφα]; linarith
    rw [this]
    have key : ρ * Real.sin (α + β) = s * r * Real.sin α + t * r * Real.sin (α + h) := by
      rw [hsr, htr, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hsinh.ne']
      exact trig_sin ρ α β h
    linear_combination key

theorem solution (c : Plane) (θ : ℝ) (n : ℕ) (hn : 3 ≤ n) (r : ℝ)
    (hr : 0 ≤ r) :
    Metric.closedBall c (r * Real.cos (Real.pi / n)) ⊆ regularPolygon n c r θ :=
  inball c θ n hn r hr
