-- Prove2me | solution 1 for ChoresWMMS.two_chores_efx_one_each
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:34:04.414879+00:00
-- url     : https://prove2.me/submissions/d6fa1ab2-e29e-4d20-a512-d71f86020b1f

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

open ChoresWMMS Finset

theorem solution (I : ChoresWMMS.Instance (Fin 2) (Fin 2)) (hw : ∀ i, 0 < I.w i)
    (hv : ∀ i e, 0 < I.v i e) (A : Fin 2 → Fin 2) :
    ((∀ i j, i ≠ j → ∀ e ∈ bundle A i,
      I.cost i (bundle A i \ {e}) / I.w i ≤ I.cost i (bundle A j) / I.w j) ↔
    A 0 ≠ A 1) ∧
    (A 0 ≠ A 1 → ∀ i, ∀ e ∈ bundle A i,
      I.cost i (bundle A i \ {e}) ≤ I.w i * I.cost i univ) := by
  have hnn : ∀ i S, 0 ≤ I.cost i S := fun i S => Finset.sum_nonneg fun e _ => (hv i e).le
  have h0 : ∀ i, I.cost i (∅ : Finset (Fin 2)) = 0 := by intro i; simp [Instance.cost]
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  -- both items with agent k, none with j: weighted EFX fails for k (remove item 0)
  have bad : ∀ k j : Fin 2, bundle A k = univ → bundle A j = ∅ →
      ¬ (∀ e ∈ bundle A k,
        I.cost k (bundle A k \ {e}) / I.w k ≤ I.cost k (bundle A j) / I.w j) := by
    intro k j hbk hbj h
    have he := h 0 (by rw [hbk]; exact mem_univ _)
    rw [hbk, hbj, h0, zero_div] at he
    have hpos : 0 < I.cost k (univ \ {0}) := by
      unfold Instance.cost
      exact Finset.sum_pos (fun x _ => hv k x) ⟨1, by simp⟩
    have := div_pos hpos (hw k)
    linarith
  -- removing the only item of a singleton bundle leaves nothing
  have sing : ∀ i e₀, bundle A i = {e₀} → ∀ e ∈ bundle A i, I.cost i (bundle A i \ {e}) = 0 := by
    intro i e₀ he e hmem
    rw [he] at hmem ⊢
    rw [mem_singleton.mp hmem, Finset.sdiff_self, h0]
  have good : ∀ i j e₀, bundle A i = {e₀} → ∀ e ∈ bundle A i,
      I.cost i (bundle A i \ {e}) / I.w i ≤ I.cost i (bundle A j) / I.w j := by
    intro i j e₀ he e hmem
    rw [sing i e₀ he e hmem, zero_div]
    exact div_nonneg (hnn _ _) (hw j).le
  have goodP : ∀ i e₀, bundle A i = {e₀} → ∀ e ∈ bundle A i,
      I.cost i (bundle A i \ {e}) ≤ I.w i * I.cost i univ := by
    intro i e₀ he e hmem
    rw [sing i e₀ he e hmem]
    exact mul_nonneg (hw i).le (hnn _ _)
  rcases hfin (A 0) with ha | ha <;> rcases hfin (A 1) with hb | hb
  · have hb0 : bundle A 0 = univ := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    have hb1 : bundle A 1 = ∅ := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    exact ⟨⟨fun h => absurd (h 0 1 (by decide)) (bad 0 1 hb0 hb1),
      fun h => absurd (ha.trans hb.symm) h⟩, fun h => absurd (ha.trans hb.symm) h⟩
  · have hb0 : bundle A 0 = {0} := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    have hb1 : bundle A 1 = {1} := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    simp only [ha, hb, ne_eq, zero_ne_one, not_false_eq_true, iff_true, forall_const]
    refine ⟨fun i j _ => ?_, fun i => ?_⟩
    · rcases hfin i with rfl | rfl
      · exact good 0 j 0 hb0
      · exact good 1 j 1 hb1
    · rcases hfin i with rfl | rfl
      · exact goodP 0 0 hb0
      · exact goodP 1 1 hb1
  · have hb0 : bundle A 0 = {1} := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    have hb1 : bundle A 1 = {0} := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    simp only [ha, hb, ne_eq, one_ne_zero, not_false_eq_true, iff_true, forall_const]
    refine ⟨fun i j _ => ?_, fun i => ?_⟩
    · rcases hfin i with rfl | rfl
      · exact good 0 j 1 hb0
      · exact good 1 j 0 hb1
    · rcases hfin i with rfl | rfl
      · exact goodP 0 1 hb0
      · exact goodP 1 0 hb1
  · have hb0 : bundle A 0 = ∅ := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    have hb1 : bundle A 1 = univ := by ext x; rcases hfin x with rfl | rfl <;> simp [bundle, ha, hb]
    exact ⟨⟨fun h => absurd (h 1 0 (by decide)) (bad 1 0 hb1 hb0),
      fun h => absurd (ha.trans hb.symm) h⟩, fun h => absurd (ha.trans hb.symm) h⟩
