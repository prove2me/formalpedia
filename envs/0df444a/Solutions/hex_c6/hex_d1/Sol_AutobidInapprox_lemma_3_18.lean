-- Prove2me | solution 1 for AutobidInapprox.lemma_3_18
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:39:20.452819+00:00
-- url     : https://prove2.me/submissions/5dcc3d90-834b-4bac-bbd0-6683d28522cd

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals

noncomputable section
open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace AutobidInapprox.Instance
variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem lib_highestOther_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem lib_bid_le_highestOther (m : N → ℝ) {i i' : N} (h : i' ≠ i) (j : S) :
    I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem lib_highestOther_le (m : N → ℝ) (i : N) (j : S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) : I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem lib_highestOther_eq (m : N → ℝ) (i i' : N) (h : i' ≠ i) (j : S)
    (hc : 0 ≤ I.bid m i' j) (hle : ∀ i'', i'' ≠ i → I.bid m i'' j ≤ I.bid m i' j) :
    I.highestOther m i j = I.bid m i' j :=
  le_antisymm (I.lib_highestOther_le m i j hc hle) (I.lib_bid_le_highestOther m h j)

theorem lib_price_ge_highestOther (m : N → ℝ) (i : N) (j : S) :
    I.highestOther m i j ≤ I.price m i j := le_max_right _ _

theorem lib_price_ge_reserve (m : N → ℝ) (i : N) (j : S) :
    I.effReserve i j ≤ I.price m i j := le_max_left _ _

theorem lib_price_eq_of_zero (m : N → ℝ) (i : N) (j : S) (h : I.effReserve i j = 0) :
    I.price m i j = I.highestOther m i j := by
  unfold price; rw [h]; exact max_eq_right (I.lib_highestOther_nonneg m i j)

section eq
variable {I} {m : N → ℝ} {x : N → S → ℝ}

theorem lib_m_ge (h : I.IsEquilibrium m x) (i : N) : 1 ≤ m i := (h.1 i).1
theorem lib_m_le (h : I.IsEquilibrium m x) (i : N) : m i ≤ I.M := (h.1 i).2
theorem lib_x_nonneg (h : I.IsEquilibrium m x) (i : N) (j : S) : 0 ≤ x i j := (h.2.1 i j).1
theorem lib_x_le_one (h : I.IsEquilibrium m x) (i : N) (j : S) : x i j ≤ 1 := (h.2.1 i j).2
theorem lib_top_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.IsTopBid m i j := (h.2.2.1 i j hx).1
theorem lib_res_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.effReserve i j ≤ I.bid m i j := (h.2.2.1 i j hx).2
theorem lib_x_zero_of_lt (h : I.IsEquilibrium m x) {i i' : N} {j : S}
    (hlt : I.bid m i j < I.bid m i' j) : x i j = 0 := by
  rcases (lib_x_nonneg h i j).lt_or_eq with hx | hx
  · exact absurd ((lib_top_of_pos h hx) i') (not_le.2 hlt)
  · exact hx.symm
theorem lib_sum_le (h : I.IsEquilibrium m x) (j : S) : ∑ i, x i j ≤ 1 := (h.2.2.2.1 j).1
theorem lib_ros (h : I.IsEquilibrium m x) (i : N) :
    ∑ j, x i j * I.price m i j ≤ ∑ j, x i j * I.val i j := h.2.2.2.2.1 i
theorem lib_pacing (h : I.IsEquilibrium m x) (i : N) (hi : m i ≠ I.M) :
    ∑ j, x i j * I.val i j = ∑ j, x i j * I.price m i j := h.2.2.2.2.2 i hi

/-- Some autobidder has a highest bid on every item (when there is an autobidder). -/
theorem lib_exists_top [Nonempty N] (m : N → ℝ) (j : S) : ∃ i, I.IsTopBid m i j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j) Finset.univ_nonempty
  exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩

/-- An item whose top bidders face no reserve price is fully allocated. -/
theorem lib_sum_eq_one (h : I.IsEquilibrium m x) (j : S) (i : N) (hi : I.IsTopBid m i j)
    (hr : I.effReserve i j = 0) : ∑ i, x i j = 1 := by
  rcases (lib_sum_le h j).lt_or_eq with hlt | heq
  · have := ((h.2.2.2.1 j).2 hlt i hi).1; rw [hr] at this; exact absurd this (lt_irrefl 0)
  · exact heq
end eq

end AutobidInapprox.Instance

namespace AutobidInapprox.Instance
variable {N S : Type} [Fintype N] [Fintype S] {I : Instance N S}

theorem lib_price_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.price m i j :=
  le_trans (I.lib_highestOther_nonneg m i j) (le_max_right _ _)

/-- A bidder that values an item at `0` pays nothing for it in equilibrium (when its multiplier is
nonnegative). -/
theorem lib_pay_zero_of_val_zero {m : N → ℝ} {x : N → S → ℝ} (heq : I.IsEquilibrium m x)
    {i : N} {j : S} (hv : I.val i j = 0) : x i j * I.price m i j = 0 := by
  rcases (lib_x_nonneg heq i j).lt_or_eq with hx | hx
  · have htop := lib_top_of_pos heq hx
    have hres := lib_res_of_pos heq hx
    have hb0 : I.bid m i j = 0 := by simp [Instance.bid, hv]
    have hp : I.price m i j ≤ 0 := by
      apply max_le (by rw [← hb0]; exact hres)
      apply I.lib_highestOther_le m i j le_rfl
      intro i' _; rw [← hb0]; exact htop i'
    have := lib_price_nonneg (I := I) m i j
    rw [le_antisymm hp this, mul_zero]
  · rw [← hx, zero_mul]

end AutobidInapprox.Instance


namespace AutobidInapprox

/-- The counterexample instance: edge bidder `0`, incumbent `1`, edge item `0`, incumbent item `1`,
`M = 1`, `ε = 1`, `γ = 0`; the edge bidder's signal on the incumbent item equals its value. -/
def cex318 : Instance (Fin 2) (Fin 2) where
  val := ![![2, 2], ![0, 1]]
  M := 1
  reserve := fun _ => 0
  signal := ![![0, 2], ![0, 0]]

def cexX : Fin 2 → Fin 2 → ℝ := fun i j => if i = 0 ∧ j = 0 then 1 else 0

end AutobidInapprox

open AutobidInapprox AutobidInapprox.Instance in
theorem solution : ¬ (∀ (γ ε : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hε : 0 < ε) {N S L : Type}
    [Fintype N] [Fintype S] (I : Instance N S) (hI : I.Valid)
    (hsig : I.GammaSignals γ) (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x),
    (2 * (1 + ε) ≤ I.M → I.signal incB incItem < I.val incB incItem →
      (∃ σ, m (c σ) = I.M) → 1 - 2 * ε ≤ x incB incItem) ∧
    (I.signal edgeB edgeItem = γ * I.val edgeB edgeItem →
      (∀ σ, m (c σ) ≤ 1 + ε) → 1 - γ ≤ x edgeB incItem)) := by
  intro H
  set I := cex318
  have hv : ∀ i j, I.val i j = ![![(2:ℝ), 2], ![0, 1]] i j := fun _ _ => rfl
  have hs : ∀ i j, I.signal i j = ![![(0:ℝ), 2], ![0, 0]] i j := fun _ _ => rfl
  have hValid : I.Valid := by
    refine ⟨?_, by simp [I, cex318], fun _ => le_rfl, ?_⟩
    · intro i j; rw [hv]; fin_cases i <;> fin_cases j <;> simp
    · intro i j; rw [hs]; fin_cases i <;> fin_cases j <;> simp
  have hsig : I.GammaSignals 0 := by
    intro i j; rw [hv, hs]; fin_cases i <;> fin_cases j <;> simp
  have hG : EdgeGadget I 1 0 1 (Empty.elim : Empty → Fin 2) 0 1 := by
    refine ⟨fun a => a.elim, by decide, fun σ => σ.elim, fun σ => σ.elim, by decide, ?_, fun σ => σ.elim,
      ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hv]; norm_num
    · intro i h1 _; fin_cases i
      · exact absurd rfl h1
      · rw [hv]; simp
    · rw [hv]; simp [I, cex318]; norm_num
    · rw [hv]; simp
    · intro i h1 h2; fin_cases i
      · exact absurd rfl h1
      · exact absurd rfl h2
    · intro j h1 h2; fin_cases j
      · exact absurd rfl h1
      · exact absurd rfl h2
    · intro j h1; fin_cases j
      · rw [hv]; simp
      · exact absurd rfl h1
  -- the equilibrium
  have hb : ∀ i j, I.bid (fun _ => 1) i j = I.val i j := fun i j => by simp [Instance.bid]
  have hEq : I.IsEquilibrium (fun _ => 1) cexX := by
    refine ⟨fun _ => ⟨le_rfl, by simp [I, cex318]⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j; simp only [cexX]; split_ifs <;> norm_num
    · intro i j hx
      simp only [cexX] at hx
      split_ifs at hx with h
      · obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, ?_⟩
        · intro i'; rw [hb, hb, hv, hv]; fin_cases i' <;> simp
        · rw [hb, hv]; simp [Instance.effReserve, I, cex318]
      · norm_num at hx
    · intro j
      fin_cases j
      · refine ⟨by simp [cexX, Fin.sum_univ_two], fun h => ?_⟩
        simp [cexX, Fin.sum_univ_two] at h
      · refine ⟨by simp [cexX, Fin.sum_univ_two], fun _ i hi => ?_⟩
        fin_cases i
        · simp [Instance.effReserve, Instance.bid, I, cex318]
        · exfalso; have := hi 0; rw [hb, hb, hv, hv] at this; simp at this
    · intro i
      have hp : ∀ j, 0 ≤ cexX i j * I.price (fun _ => 1) i j := fun j =>
        mul_nonneg (by simp only [cexX]; split_ifs <;> norm_num) (lib_price_nonneg _ _ _)
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hp00 : I.price (fun _ => 1) 0 0 = 0 := by
        apply le_antisymm _ (lib_price_nonneg _ _ _)
        unfold Instance.price
        apply max_le
        · simp [Instance.effReserve, I, cex318]
        · apply I.lib_highestOther_le _ 0 0 (by norm_num)
          intro i' hi'; fin_cases i'
          · exact absurd rfl hi'
          · rw [hb, hv]; simp
      fin_cases i
      · simp [cexX, hp00, hv]
      · simp [cexX]
    · intro i hi; exact absurd (by simp [I, cex318]) hi
  have := (H 0 1 le_rfl (by norm_num) one_pos I hValid hsig 0 1 Empty.elim 0 1 hG (fun _ => 1) cexX hEq).2
    (by rw [hs, hv]; simp) (fun σ => σ.elim)
  simp [cexX] at this
  norm_num at this
