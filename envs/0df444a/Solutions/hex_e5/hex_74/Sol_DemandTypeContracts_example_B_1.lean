-- Prove2me | solution 1 for DemandTypeContracts.example_B_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T07:53:23.664255+00:00
-- url     : https://prove2.me/submissions/f09e3527-cb5f-4170-bdb2-4330b78061e2

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace ExB1

open DemandTypeContracts

/-- The valuation of Example B.1. -/
noncomputable def g : Valuation 3 := fun S => if S.card ≤ 1 then 0 else 1

lemma all_sets : ∀ T : Finset (Fin 3), T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {2} ∨
    T = {0, 1} ∨ T = {0, 2} ∨ T = {1, 2} ∨ T = {0, 1, 2} := by decide

lemma u0 (p : Price 3) : buyerUtility g p ∅ = 0 := by simp [buyerUtility, bundleCost, g]
lemma u1 (p : Price 3) (i : Fin 3) : buyerUtility g p {i} = - p i := by
  simp [buyerUtility, bundleCost, g]
lemma u2 (p : Price 3) (i j : Fin 3) (h : i ≠ j) :
    buyerUtility g p {i, j} = 1 - (p i + p j) := by
  simp [buyerUtility, bundleCost, g, Finset.card_pair h, Finset.sum_pair h]
lemma u3 (p : Price 3) : buyerUtility g p {0, 1, 2} = 1 - (p 0 + p 1 + p 2) := by
  have : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [this]
  simp [buyerUtility, bundleCost, g, Fin.sum_univ_three]

lemma dem_iff (p : Price 3) (S : Bundle 3) : IsDemanded g p S ↔
    0 ≤ buyerUtility g p S ∧ - p 0 ≤ buyerUtility g p S ∧ - p 1 ≤ buyerUtility g p S ∧
    - p 2 ≤ buyerUtility g p S ∧ 1 - (p 0 + p 1) ≤ buyerUtility g p S ∧
    1 - (p 0 + p 2) ≤ buyerUtility g p S ∧ 1 - (p 1 + p 2) ≤ buyerUtility g p S ∧
    1 - (p 0 + p 1 + p 2) ≤ buyerUtility g p S := by
  constructor
  · intro h
    have a := h ∅
    have b := h {0}
    have c := h {1}
    have d := h {2}
    have e := h {0, 1}
    have f := h {0, 2}
    have k := h {1, 2}
    have l := h {0, 1, 2}
    rw [u0] at a
    rw [u1] at b c d
    rw [u2 _ _ _ (by decide)] at e f k
    rw [u3] at l
    exact ⟨a, b, c, d, e, f, k, l⟩
  · rintro ⟨a, b, c, d, e, f, k, l⟩ T
    rcases all_sets T with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rwa [u0]
    · rwa [u1]
    · rwa [u1]
    · rwa [u1]
    · rwa [u2 _ _ _ (by decide)]
    · rwa [u2 _ _ _ (by decide)]
    · rwa [u2 _ _ _ (by decide)]
    · rwa [u3]

/-- Raising the price of an item outside `S` keeps `S` demanded. -/
lemma keep {f : Valuation 3} {p : Price 3} {i : Fin 3} {d : ℝ} {S : Bundle 3} (hd : 0 ≤ d)
    (hS : IsDemanded f p S) (hi : i ∉ S) : IsDemanded f (onePriceIncrease p i d) S := by
  have cost : ∀ T : Bundle 3, bundleCost (onePriceIncrease p i d) T
      = bundleCost p T + if i ∈ T then d else 0 := by
    intro T
    simp [bundleCost, onePriceIncrease, Finset.sum_add_distrib]
  intro T
  have h := hS T
  unfold buyerUtility at *
  rw [cost, cost, if_neg hi]
  split_ifs <;> linarith

set_option maxHeartbeats 4000000 in
lemma plus : IsGSCPlus g := by
  refine ⟨fun S => by unfold g; split_ifs <;> norm_num, ?_⟩
  intro p i d S hp hd hS
  by_cases hi : i ∈ S
  swap
  · exact ⟨S, keep hd hS hi, by rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hi]; simp⟩
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  by_cases hS' : IsDemanded g (onePriceIncrease p i d) S
  · refine ⟨S, hS', ?_⟩
    clear hS hS'
    revert i S
    decide
  · have key : ∃ T ∈ ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} : Finset (Bundle 3)),
        IsDemanded g (onePriceIncrease p i d) T ∧
        (((S \ {i}) \ T) ∪ (T \ (S \ {i}))).card ≤ 1 := by
      rw [dem_iff] at hS hS'
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
        clear hS hS' hi; revert i; decide
      all_goals
        rcases all_sets S with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | (exfalso; revert hi; decide) | skip
      all_goals
        simp only [u1, u3, u2 _ 0 1 (by decide), u2 _ 0 2 (by decide), u2 _ 1 2 (by decide),
          onePriceIncrease, Fin.isValue, Fin.reduceEq, if_true, if_false,
          add_zero, not_and_or, not_le] at hS hS'
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hS
      all_goals
        rcases hS' with h | h | h | h | h | h | h | h <;>
        rcases le_total (p 0 + p 1) 1 with c1 | c1 <;>
        rcases le_total (p 0 + p 2) 1 with c2 | c2 <;>
        rcases le_total (p 1 + p 2) 1 with c3 | c3 <;>
        first
        | (exfalso; linarith)
        | (refine ⟨∅, by decide, ?_, by decide⟩
           rw [dem_iff, u0]
           simp only [onePriceIncrease, Fin.isValue, Fin.reduceEq, if_true, if_false,
             add_zero]
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
        | (refine ⟨{0, 1}, by decide, ?_, by decide⟩
           rw [dem_iff, u2 _ 0 1 (by decide)]
           simp only [onePriceIncrease, Fin.isValue, Fin.reduceEq, if_true, if_false,
             add_zero]
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
        | (refine ⟨{0, 2}, by decide, ?_, by decide⟩
           rw [dem_iff, u2 _ 0 2 (by decide)]
           simp only [onePriceIncrease, Fin.isValue, Fin.reduceEq, if_true, if_false,
             add_zero]
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
        | (refine ⟨{1, 2}, by decide, ?_, by decide⟩
           rw [dem_iff, u2 _ 1 2 (by decide)]
           simp only [onePriceIncrease, Fin.isValue, Fin.reduceEq, if_true, if_false,
             add_zero]
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith)
    obtain ⟨T, -, hT⟩ := key
    exact ⟨T, hT⟩

lemma not_gsc : ¬ IsGSC g := by
  rintro ⟨-, A, hA⟩
  obtain ⟨x, y, hxy, hs⟩ : ∃ x y : Fin 3, x ≠ y ∧ (x ∈ A ↔ y ∈ A) := by
    clear hA; revert A; decide
  let p : Price 3 := fun i => if i = x ∨ i = y then 1 / 2 else 10
  have hd : IsDemanded g p {x, y} := by
    rw [dem_iff, u2 _ _ _ hxy]
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | (simp [p]; try norm_num)
  obtain ⟨T, hT, hc⟩ := hA p x 10 {x, y}
    (fun i => by simp only [p]; split_ifs <;> norm_num) (by norm_num) hd
  have hy : y ∈ T := by
    split_ifs at hc with hxA
    · exact hc.1 (by simp [hxy.symm, hs.1 hxA])
    · exact hc.1 (by simp [hxy.symm, hs.not.1 hxA])
  rw [dem_iff] at hT
  have h0 := hT.1
  clear hA hc hd hs hT
  rcases all_sets T with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    [rw [u0] at h0; rw [u1] at h0; rw [u1] at h0; rw [u1] at h0;
     rw [u2 _ _ _ (by decide)] at h0; rw [u2 _ _ _ (by decide)] at h0;
     rw [u2 _ _ _ (by decide)] at h0; rw [u3] at h0] <;>
    fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hxy
    | (exfalso; revert hy; decide)
    | (exfalso; revert h0; simp [p, onePriceIncrease]; try norm_num)

end ExB1

theorem solution :
    let f : DemandTypeContracts.Valuation 3 := fun S => if S.card ≤ 1 then 0 else 1
    DemandTypeContracts.IsGSCPlus f ∧ ¬ DemandTypeContracts.IsGSC f :=
  ⟨ExB1.plus, ExB1.not_gsc⟩
