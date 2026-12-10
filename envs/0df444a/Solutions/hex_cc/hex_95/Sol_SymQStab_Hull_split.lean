-- Prove2me | solution 1 for SymQStab.Hull.split
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T07:58:59.356965+00:00
-- url     : https://prove2.me/submissions/963ef616-cc64-41aa-9094-841dad98c102

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_8b.hex_71.Def_SymQStabHull

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9)
open SymQStab.Structure (IsMonotone)
open SymQStab.Hull (fracPts pert)

namespace HullSplit

theorem mem_fracPts {N : ℕ} {f : (Fin N → Bool) → ℝ} {x : Fin N → Bool} :
    x ∈ fracPts f ↔ |f x| < 1 := by
  simp [fracPts]

theorem pert_x {N : ℕ} {f : (Fin N → Bool) → ℝ} {x y : Fin N → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t x = f x + t := by
  simp [pert, hxy]

theorem pert_y {N : ℕ} {f : (Fin N → Bool) → ℝ} {x y : Fin N → Bool} (hxy : x ≠ y) (t : ℝ) :
    pert f x y t y = f y - t := by
  simp [pert, hxy.symm]
  ring

theorem pert_of_ne {N : ℕ} {f : (Fin N → Bool) → ℝ} {x y z : Fin N → Bool} (hzx : z ≠ x) (hzy : z ≠ y) (t : ℝ) :
    pert f x y t z = f z := by
  simp [pert, hzx, hzy]

theorem isBounded_pert {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsBounded f) {x y : Fin N → Bool} (hxy : x ≠ y)
    {t : ℝ} (hx : |f x + t| ≤ 1) (hy : |f y - t| ≤ 1) : IsBounded (pert f x y t) := by
  intro z
  by_cases hzx : z = x
  · subst hzx; rw [pert_x hxy]; exact hx
  by_cases hzy : z = y
  · subst hzy; rw [pert_y hxy]; exact hy
  rw [pert_of_ne hzx hzy]; exact hf z

theorem sum_pert {N : ℕ} (f : (Fin N → Bool) → ℝ) (x y : Fin N → Bool) (t : ℝ) :
    ∑ z, pert f x y t z = ∑ z, f z := by
  let δx : (Fin N → Bool) → ℝ := fun z => if z = x then 1 else 0
  let δy : (Fin N → Bool) → ℝ := fun z => if z = y then 1 else 0
  let g : (Fin N → Bool) → ℝ := fun z => t * (δx z - δy z)
  have h1 : ∑ z, δx z = 1 := by
    simp only [δx]
    exact Fintype.sum_ite_eq' x 1
  have h2 : ∑ z, δy z = 1 := by
    simp only [δy]
    exact Fintype.sum_ite_eq' y 1
  have hdiff : (∑ z, (δx z - δy z)) = 0 := by
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  have hmul : (∑ z, (t * (δx z - δy z))) = 0 := by
    rw [← Finset.mul_sum, hdiff, mul_zero]
  have hg : (∑ z, g z) = 0 := by
    simp only [g]
    exact hmul
  unfold pert
  show (∑ z, (f z + g z)) = ∑ z, f z
  rw [Finset.sum_add_distrib, hg, add_zero]

theorem fracPts_pert_subset {N : ℕ} {f : (Fin N → Bool) → ℝ} {x y : Fin N → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) (t : ℝ) : fracPts (pert f x y t) ⊆ fracPts f := by
  intro z hz
  by_cases hzx : z = x
  · rw [hzx]; exact hx
  by_cases hzy : z = y
  · rw [hzy]; exact hy
  rw [mem_fracPts, pert_of_ne hzx hzy] at hz
  exact mem_fracPts.mpr hz

theorem fracPts_pert_ssubset {N : ℕ} {f : (Fin N → Bool) → ℝ} {x y : Fin N → Bool} (hx : x ∈ fracPts f)
    (hy : y ∈ fracPts f) {t : ℝ} (h : ¬ |pert f x y t x| < 1 ∨ ¬ |pert f x y t y| < 1) :
    fracPts (pert f x y t) ⊂ fracPts f := by
  rw [Finset.ssubset_iff_of_subset (fracPts_pert_subset hx hy t)]
  rcases h with h | h
  · exact ⟨x, hx, fun hm => h (mem_fracPts.mp hm)⟩
  · exact ⟨y, hy, fun hm => h (mem_fracPts.mp hm)⟩

end HullSplit

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ),
      IsBalanced f → IsBounded f → 1 < (fracPts f).card →
      ∃ (f₁ f₂ : (Fin N → Bool) → ℝ) (a b : ℝ),
        0 < a ∧ 0 < b ∧ a + b = 1 ∧
        (∀ z, f z = a * f₁ z + b * f₂ z) ∧
        IsBalanced f₁ ∧ IsBounded f₁ ∧
        IsBalanced f₂ ∧ IsBounded f₂ ∧
        (fracPts f₁).card < (fracPts f).card ∧
        (fracPts f₂).card < (fracPts f).card := by
  intro N f hbal hf h2
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  have hfx := abs_lt.mp (HullSplit.mem_fracPts.mp hx)
  have hfy := abs_lt.mp (HullSplit.mem_fracPts.mp hy)
  set tp := min (1 - f x) (1 + f y) with htp
  set tm := max (-1 - f x) (f y - 1) with htm
  have htp0 : 0 < tp := lt_min (by linarith) (by linarith)
  have htm0 : tm < 0 := max_lt (by linarith) (by linarith)
  have htp1 : tp ≤ 1 - f x := min_le_left _ _
  have htp2 : tp ≤ 1 + f y := min_le_right _ _
  have htm1 : -1 - f x ≤ tm := le_max_left _ _
  have htm2 : f y - 1 ≤ tm := le_max_right _ _
  refine ⟨pert f x y tm, pert f x y tp, tp / (tp - tm), -tm / (tp - tm), ?_⟩
  have hd : 0 < tp - tm := by linarith
  have hd0 : tp - tm ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_pos htp0 hd
  · exact div_pos (by linarith) hd
  · field_simp
    ring
  · intro z
    have hab : tp / (tp - tm) + -tm / (tp - tm) = 1 := by field_simp; ring
    have hab0 : tp / (tp - tm) * tm + -tm / (tp - tm) * tp = 0 := by field_simp; ring
    simp only [pert]
    linear_combination (-f z) * hab -
      ((if z = x then (1 : ℝ) else 0) - (if z = y then (1 : ℝ) else 0)) * hab0
  · unfold IsBalanced
    rw [HullSplit.sum_pert, hbal]
  · exact HullSplit.isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · unfold IsBalanced
    rw [HullSplit.sum_pert, hbal]
  · exact HullSplit.isBounded_pert hf hxy (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · apply Finset.card_lt_card
    apply HullSplit.fracPts_pert_ssubset hx hy
    rw [HullSplit.pert_x hxy, HullSplit.pert_y hxy]
    rcases max_choice (-1 - f x) (f y - 1) with h | h
    · left; rw [← htm] at h; rw [h, show f x + (-1 - f x) = -1 by ring]; norm_num
    · right; rw [← htm] at h; rw [h, show f y - (f y - 1) = 1 by ring]; norm_num
  · apply Finset.card_lt_card
    apply HullSplit.fracPts_pert_ssubset hx hy
    rw [HullSplit.pert_x hxy, HullSplit.pert_y hxy]
    rcases min_choice (1 - f x) (1 + f y) with h | h
    · left; rw [← htp] at h; rw [h, show f x + (1 - f x) = 1 by ring]; norm_num
    · right; rw [← htp] at h; rw [h, show f y - (1 + f y) = -1 by ring]; norm_num
