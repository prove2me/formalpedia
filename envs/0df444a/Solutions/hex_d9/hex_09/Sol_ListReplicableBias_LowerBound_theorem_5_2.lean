-- Prove2me | solution 1 for ListReplicableBias.LowerBound.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:44:10.349776+00:00
-- url     : https://prove2.me/submissions/56298e73-c588-4edc-83aa-18895865a6d3

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability
import Theorems.hex_26.hex_2a.Thm_ListReplicableBias_LowerBound_discrete_neighborhood_sperner

noncomputable section

open MeasureTheory
open scoped ENNReal
open ListReplicableBias.LowerBound

namespace TFork

lemma grid_transfer {d : ℕ} {C : Type*} (a b r : ℝ) (χ : (Fin d → ℝ) → C) (hab : a < b)
    (hχ : IsSpernerKKMColoring a b χ) (hr : 0 < r) (n m : ℕ) (hn : 0 < n)
    (hm : (m : ℝ) * (b - a) < r * n) :
    ∃ p ∈ cube d a b, ∃ T : Finset (Fin d → ℝ),
      (∀ q ∈ T, q ∈ cube d a b ∩ openBall p r) ∧ Set.InjOn χ (T : Set (Fin d → ℝ)) ∧
      ((n : ℝ) + 2 * m) ^ d ≤ (T.card : ℝ) * ((n : ℝ) + m) ^ d := by
  set s := b - a with hs
  have hs0 : 0 < s := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc0 : 0 < s / n := by positivity
  set φ : (Fin d → ℤ) → (Fin d → ℝ) := fun k i => a + s / n * (k i) with hφ
  have hφmem : ∀ k : Fin d → ℤ, (∀ i, 0 ≤ k i ∧ k i ≤ n) → φ k ∈ cube d a b := by
    intro k hk i
    have h0 : (0:ℝ) ≤ k i := by exact_mod_cast (hk i).1
    have h1 : (k i : ℝ) ≤ n := by exact_mod_cast (hk i).2
    constructor
    · simp only [hφ]; nlinarith
    · simp only [hφ]
      have : s / n * (k i) ≤ s / n * n := mul_le_mul_of_nonneg_left h1 hc0.le
      rw [div_mul_cancel₀ _ hn'.ne'] at this
      linarith
  have hφinj : Function.Injective φ := by
    intro k l h
    funext i
    have h2 := congrFun h i
    simp only [hφ] at h2
    have : (k i : ℝ) = l i := mul_left_cancel₀ hc0.ne' (add_left_cancel h2)
    exact_mod_cast this
  obtain ⟨P, hP, T', hT', hinj, hcard⟩ :=
    discrete_neighborhood_sperner (C := C) n m (fun k => χ (φ k)) (by
      intro x y hx hy i hxi hyi
      apply hχ (φ x) (hφmem x hx) (φ y) (hφmem y hy) i
      · simp [hφ, hxi]
      · simp only [hφ, hyi]; push_cast; field_simp; ring)
  refine ⟨φ P, hφmem P hP, T'.image φ, ?_, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    refine ⟨hφmem y (fun i => ⟨(hT' y hy i).1, (hT' y hy i).2.1⟩), ?_⟩
    show ‖φ P - φ y‖ < r
    rw [pi_norm_lt_iff hr]
    intro i
    simp only [Pi.sub_apply, hφ, Real.norm_eq_abs]
    have h3 : |(y i : ℝ) - P i| ≤ m := by exact_mod_cast (hT' y hy i).2.2
    have : a + s / n * (P i) - (a + s / n * (y i)) = - (s / n * ((y i : ℝ) - P i)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos hc0]
    calc s / n * |(y i : ℝ) - P i| ≤ s / n * m := mul_le_mul_of_nonneg_left h3 hc0.le
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hn']; linarith [mul_comm (m:ℝ) s]
  · intro q1 hq1 q2 hq2 h
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq1 hq2
    obtain ⟨y1, hy1, rfl⟩ := hq1
    obtain ⟨y2, hy2, rfl⟩ := hq2
    rw [hinj hy1 hy2 h]
  · rw [Finset.card_image_of_injective _ hφinj]; exact hcard

end TFork

theorem solution {d : ℕ} {C : Type*} (a b r : ℝ)
    (χ : (Fin d → ℝ) → C) (hab : a < b)
    (hχ : IsSpernerKKMColoring a b χ) (hr : 0 < r) (hrs : r ≤ (b - a) / 2) :
    ∃ p ∈ cube d a b, ∃ T : Finset (Fin d → ℝ),
      (∀ q ∈ T, q ∈ cube d a b ∩ openBall p r) ∧
      Set.InjOn χ (T : Set (Fin d → ℝ)) ∧
      (1 + (2 / 3 : ℝ) * (r / (b - a))) ^ d ≤ (T.card : ℝ) := by
  have hs0 : 0 < b - a := by linarith
  set ρ := r / (b - a) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 2 := by rw [hρ, div_le_iff₀ hs0]; linarith
  set X := (1 + (2 / 3 : ℝ) * ρ) ^ d with hX
  set f : ℝ → ℝ := fun t => (1 + t / (1 + t)) ^ d with hf
  have hXY : X ≤ f ρ := by
    apply pow_le_pow_left₀ (by positivity)
    have : (2 / 3 : ℝ) * ρ ≤ ρ / (1 + ρ) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  set K0 : ℝ := ((⌈X⌉ - 1 : ℤ) : ℝ) with hK0def
  have hK0 : K0 < f ρ := by
    have : (⌈X⌉ : ℝ) < X + 1 := Int.ceil_lt_add_one X
    simp only [hK0def]; push_cast; linarith
  have hcont : ContinuousAt f ρ := by
    have h1 : (1 + ρ) ≠ 0 := by positivity
    simp only [hf]
    exact ((continuousAt_const.add (continuousAt_id.div (continuousAt_const.add continuousAt_id)
      h1)).pow d)
  have hev : ∀ᶠ t in nhds ρ, K0 < f t := hcont.eventually (lt_mem_nhds hK0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hlo : max (ρ - δ) 0 < ρ := max_lt (sub_lt_self ρ hδ) hρ0
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
  have hqpos : (0:ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hfq : K0 < f q := hball (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_left (ρ - δ) 0])
  have hqpos' : 0 < q := by exact_mod_cast hqpos
  have hnumpos : 0 < q.num := Rat.num_pos.2 hqpos'
  set n := q.den with hn
  set m := q.num.toNat with hmdef
  have hnum : (m : ℝ) = q.num := by
    have : (m : ℤ) = q.num := Int.toNat_of_nonneg hnumpos.le
    exact_mod_cast this
  have hqeq : (q : ℝ) = m / n := by rw [hnum, Rat.cast_def]
  have hn0 : 0 < n := q.den_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hm : (m:ℝ) * (b - a) < r * n := by
    have : (m:ℝ) / n < r / (b - a) := by rw [← hqeq]; exact hq2
    rw [div_lt_div_iff₀ hn' hs0] at this; linarith
  obtain ⟨p, hp, T, hT, hinj, hcard⟩ := TFork.grid_transfer a b r χ hab hχ hr n m hn0 hm
  refine ⟨p, hp, T, hT, hinj, ?_⟩
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hfq' : f q = (((n:ℝ) + 2 * m) / ((n:ℝ) + m)) ^ d := by
    simp only [hf, hqeq]
    congr 1
    field_simp
    ring
  have hle : f q ≤ T.card := by
    rw [hfq', div_pow, div_le_iff₀ (by positivity)]; exact hcard
  have hlt : ((⌈X⌉ - 1 : ℤ) : ℝ) < ((T.card : ℤ) : ℝ) := by
    have := lt_of_lt_of_le hfq hle
    simpa [hK0def] using this
  have hlt' : ⌈X⌉ - 1 < (T.card : ℤ) := by exact_mod_cast hlt
  have hc : ⌈X⌉ ≤ (T.card : ℤ) := by omega
  have := Int.ceil_le.1 hc
  simpa using this
