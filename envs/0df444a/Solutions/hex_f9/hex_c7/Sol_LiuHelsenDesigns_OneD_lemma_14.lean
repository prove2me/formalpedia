-- Prove2me | solution 1 for LiuHelsenDesigns.OneD.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T02:40:31.032948+00:00
-- url     : https://prove2.me/submissions/6741f168-a8c5-4ac3-bcc8-ee14c5d203fa

import Definitions.hex_9e.hex_db.Def_LiuHelsenDesigns_OneD_elementary

open LiuHelsenDesigns.OneD

private theorem elementary_add {R : Type} [Ring R] {i j : Fin 3} (h : i ≠ j) (r s : R) :
    elementary i j r * elementary i j s = elementary i j (r + s) := by
  simp [elementary, Matrix.single_add, add_mul, mul_add, h.symm]
  abel

private theorem elementary_commutator {R : Type} [Ring R] {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (r s : R) :
    elementary i k r * elementary k j s * elementary i k (-r) * elementary k j (-s) =
      elementary i j (r * s) := by
  simp [elementary, add_mul, mul_add, hij.symm, hik.symm,
    hkj.symm, add_assoc, add_left_comm, add_comm]
  simp only [← Matrix.single_neg]
  abel

private theorem third_index {i j : Fin 3} (h : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem adjacent_or_corners {i j : Fin 3} (h : i ≠ j) :
    (i, j) ∈ ({(0, 1), (1, 2), (1, 0), (2, 1)} : Finset (Fin 3 × Fin 3)) ∨
      (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem solution (l : ℕ) :
    EL (Fin 3) (FreeRing (Fin l)) = Submonoid.closure (freeGenerators l) := by
  let H := Submonoid.closure (freeGenerators l)
  have hunit (i j : Fin 3) (hij : i ≠ j) :
      elementary i j (1 : FreeRing (Fin l)) ∈ H ∧
      elementary i j (-1 : FreeRing (Fin l)) ∈ H := by
    exact ⟨Submonoid.subset_closure (Or.inl ⟨i, j, hij, Or.inl rfl⟩),
      Submonoid.subset_closure (Or.inl ⟨i, j, hij, Or.inr rfl⟩)⟩
  have hadj (w : Fin l) (p : Fin 3 × Fin 3)
      (hp : p ∈ ({(0, 1), (1, 2), (1, 0), (2, 1)} : Finset (Fin 3 × Fin 3))) :
      elementary p.1 p.2 (FreeRing.of w) ∈ H ∧
      elementary p.1 p.2 (-FreeRing.of w) ∈ H := by
    exact ⟨Submonoid.subset_closure (Or.inr ⟨w, p, hp, Or.inl rfl⟩),
      Submonoid.subset_closure (Or.inr ⟨w, p, hp, Or.inr rfl⟩)⟩
  have hcomm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j)
      {r s : FreeRing (Fin l)}
      (hr : elementary i k r ∈ H ∧ elementary i k (-r) ∈ H)
      (hs : elementary k j s ∈ H ∧ elementary k j (-s) ∈ H) :
      elementary i j (r * s) ∈ H := by
    rw [← elementary_commutator hij hik hkj]
    exact H.mul_mem (H.mul_mem (H.mul_mem hr.1 hs.1) hr.2) hs.2
  have hgen (w : Fin l) (i j : Fin 3) (hij : i ≠ j) :
      elementary i j (FreeRing.of w) ∈ H ∧ elementary i j (-FreeRing.of w) ∈ H := by
    have hcorner (i j : Fin 3) (hij : i ≠ j) (hi : i ≠ 1) (hj : (1 : Fin 3) ≠ j)
        (hp : (i, (1 : Fin 3)) ∈ ({(0, 1), (1, 2), (1, 0), (2, 1)} :
          Finset (Fin 3 × Fin 3))) :
        elementary i j (FreeRing.of w) ∈ H ∧ elementary i j (-FreeRing.of w) ∈ H := by
      have ha := hadj w (i, 1) hp
      refine ⟨?_, ?_⟩
      · simpa only [mul_one] using hcomm hij hi hj ha (hunit 1 j hj)
      · simpa only [neg_neg, mul_one] using hcomm hij hi hj ⟨ha.2, by simpa only [neg_neg] using ha.1⟩
          (hunit 1 j hj)
    rcases adjacent_or_corners hij with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj w (i, j) h
    · exact hcorner 0 2 (by decide) (by decide) (by decide) (by decide)
    · exact hcorner 2 0 (by decide) (by decide) (by decide) (by decide)
  have hall (r : FreeRing (Fin l)) :
      ∀ i j : Fin 3, i ≠ j →
        elementary i j r ∈ H ∧ elementary i j (-r) ∈ H := by
    induction r using FreeRing.induction_on with
    | hn1 =>
      intro i j hij
      simpa only [neg_neg] using (hunit i j hij).symm
    | hb w => exact hgen w
    | ha r s hr hs =>
      intro i j hij
      obtain ⟨hrp, hrn⟩ := hr i j hij
      obtain ⟨hsp, hsn⟩ := hs i j hij
      constructor
      · rw [← elementary_add hij]
        exact H.mul_mem hrp hsp
      · rw [neg_add, ← elementary_add hij]
        exact H.mul_mem hrn hsn
    | hm r s hr hs =>
      intro i j hij
      obtain ⟨k, hik, hkj⟩ := third_index hij
      refine ⟨hcomm hij hik hkj (hr i k hik) (hs k j hkj), ?_⟩
      rw [← neg_mul]
      apply hcomm hij hik hkj _ (hs k j hkj)
      simpa only [neg_neg] using (hr i k hik).symm
  apply le_antisymm
  · apply Submonoid.closure_le.mpr
    rintro _ ⟨i, j, h, r, rfl⟩
    exact (hall r i j h).1
  · apply Submonoid.closure_le.mpr
    rintro _ (⟨i, j, h, eq | eq⟩ | ⟨w, p, hp, eq | eq⟩)
    · exact Submonoid.subset_closure ⟨i, j, h, 1, eq⟩
    · exact Submonoid.subset_closure ⟨i, j, h, -1, eq⟩
    all_goals
      have hp' : p.1 ≠ p.2 := by
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> first | decide | (exfalso; exact (by decide : ¬ _ ∈ _) hp)
      exact Submonoid.subset_closure ⟨p.1, p.2, hp', _, eq⟩
