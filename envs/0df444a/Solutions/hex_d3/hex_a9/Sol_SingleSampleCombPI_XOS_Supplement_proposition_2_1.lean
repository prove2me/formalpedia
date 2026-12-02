-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:11:03.238177+00:00
-- url     : https://prove2.me/submissions/16ab4e8c-7385-4aef-bab4-db7ad48e38b9

import Definitions.hex_6e.hex_96.Def_SingleSampleCombPI_XOS_Supplement_Continuous

set_option autoImplicit false
set_option maxHeartbeats 800000

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

private theorem capped_ratio_le (a x y c : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hc : 0 ≤ c) (hyx : y ≤ x) :
    (a * min x c / x) * y ≤ a * min y c := by
  by_cases hx0 : x = 0
  · simpa [hx0, min_eq_left hc] using mul_nonneg ha (le_min hy hc)
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hratio : 0 ≤ min x c / x := div_nonneg (le_min hx hc) hx
  have hr1 : min x c / x ≤ 1 := (div_le_one hxp).2 (min_le_left _ _)
  have hxy : (min x c / x) * y ≤ min y c := by
    apply le_min
    · calc
        (min x c / x) * y ≤ 1 * y := mul_le_mul_of_nonneg_right hr1 hy
        _ = y := one_mul y
    · calc
        (min x c / x) * y ≤ (min x c / x) * x :=
          mul_le_mul_of_nonneg_left hyx hratio
        _ = min x c := div_mul_cancel₀ _ hx0
        _ ≤ c := min_le_right _ _
  calc
    (a * min x c / x) * y = a * ((min x c / x) * y) := by ring
    _ ≤ a * min y c := mul_le_mul_of_nonneg_left hxy ha

theorem solution {m : ℕ} (v : Vec m → ℝ) (hv : IsValuation .divisible v) :
    (∃ q : Vec m → Vec m, IsSupporting .divisible v q) ↔ IsCappedXOS v := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    let cl : Cube m → CappedClause m := fun c =>
      ⟨q c.1, (hq c.1 c.2).1, c⟩
    refine ⟨Set.range cl, ?_⟩
    intro x hx
    constructor
    · rintro h ⟨c, rfl⟩
      let y : Vec m := fun j => min (x j) (c.1 j)
      have hy : InDom .divisible y := by
        intro j
        exact ⟨le_min (hx j).1 (c.2 j).1, (min_le_left _ _).trans (hx j).2⟩
      calc
        (cl c).value x = dot (q c.1) y := rfl
        _ ≤ v y := (hq c.1 c.2).2.2 y hy (fun j => min_le_right _ _)
        _ ≤ v x := hv.2.2 y x hy hx (fun j => min_le_left _ _)
    · refine ⟨cl ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
      change (∑ j, q x j * min (x j) (x j)) = v x
      simpa only [min_self, dot] using (hq x hx).2.1
  · rintro ⟨L, hL⟩
    have hex : ∀ x : Cube m, ∃ c : CappedClause m, c ∈ L ∧ c.value x.1 = v x.1 := by
      intro x
      exact (hL x.1 x.2).2
    choose cl hclL hclv using hex
    let q : Vec m → Vec m := fun x j =>
      if hx : InDom .divisible x then
        (cl ⟨x, hx⟩).slope j * min (x j) ((cl ⟨x, hx⟩).cap.1 j) / x j
      else 0
    refine ⟨q, ?_⟩
    intro x hx
    let c := cl ⟨x, hx⟩
    have hq : q x = fun j => c.slope j * min (x j) (c.cap.1 j) / x j := by
      funext j
      simp only [q, dif_pos hx, c]
    rw [hq]
    constructor
    · intro j
      exact div_nonneg (mul_nonneg (c.nonneg j) (le_min (hx j).1 (c.cap.2 j).1))
        (hx j).1
    constructor
    · calc
        dot (fun j => c.slope j * min (x j) (c.cap.1 j) / x j) x = c.value x := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hx0 : x j = 0
          · simp [hx0, min_eq_left (c.cap.2 j).1]
          · exact div_mul_cancel₀ _ hx0
        _ = v x := hclv ⟨x, hx⟩
    · intro y hy hyx
      calc
        dot (fun j => c.slope j * min (x j) (c.cap.1 j) / x j) y ≤ c.value y := by
          apply Finset.sum_le_sum
          intro j _
          exact capped_ratio_le _ _ _ _ (c.nonneg j) (hx j).1 (hy j).1
            (c.cap.2 j).1 (hyx j)
        _ ≤ v y := (hL y hy).1 c (hclL ⟨x, hx⟩)

