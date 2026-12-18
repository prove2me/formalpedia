-- Prove2me | solution 1 for AutobidInapprox.lemma_3_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:29:33.610282+00:00
-- url     : https://prove2.me/submissions/0e324fff-263f-4585-b8a9-66413c0985e6

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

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


open AutobidInapprox AutobidInapprox.Instance in
theorem solution (ε : ℝ) (hε : 0 < ε) {N S L : Type} [Fintype N] [Fintype S]
    (I : Instance N S) (hI : I.Valid) (hsig : ∀ i j, I.signal i j = 0)
    (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    (2 * (1 + ε) ≤ I.M → (∃ σ, m (c σ) = I.M) → 1 - 2 * ε ≤ x incB incItem) ∧
    ((∀ σ, m (c σ) ≤ 1 + ε) → x edgeB incItem = 1) := by
  set E := edgeB
  set J := incB
  set e := edgeItem
  set t := incItem
  have hM1 : 1 ≤ I.M := hI.2.1
  have hMpos : 0 < I.M := by linarith
  have hmge := lib_m_ge heq
  have hmle := lib_m_le heq
  have hxn := lib_x_nonneg heq
  have hb : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hresE : ∀ i, I.effReserve i e = 0 := by
    intro i; simp [Instance.effReserve, hG.reserve_edge, hsig]
  have hresT : ∀ i, I.effReserve i t = 0 := by
    intro i; simp [Instance.effReserve, hG.reserve_inc, hsig]
  have hprE : ∀ i, I.price m i e = I.highestOther m i e := fun i => I.lib_price_eq_of_zero m i e (hresE i)
  have hprT : ∀ i, I.price m i t = I.highestOther m i t := fun i => I.lib_price_eq_of_zero m i t (hresT i)
  have hne := hG.edge_ne_inc
  -- bids on the edge item are at most 1 except for E
  have hbidE_le : ∀ i, i ≠ E → I.bid m i e ≤ 1 := by
    intro i hi
    rw [hb]
    by_cases hc : ∃ σ, i = c σ
    · obtain ⟨σ, rfl⟩ := hc
      rw [hG.val_c_edge σ]
      have := hmle (c σ)
      rw [mul_one_div, div_le_one hMpos]; exact this
    · push Not at hc
      rw [hG.val_other_edge i hi hc, mul_zero]; exact zero_le_one
  have hbidE : I.bid m E e = m E * (1 + ε) := by rw [hb, hG.val_edge_edge]
  have hEtop_strict : ∀ i, i ≠ E → I.bid m i e < I.bid m E e := by
    intro i hi; rw [hbidE]
    have := hbidE_le i hi
    have : 1 * (1 + ε) ≤ m E * (1 + ε) := mul_le_mul_of_nonneg_right (hmge E) (by linarith)
    linarith
  have hxEe : x E e = 1 := by
    have h0 : ∀ i, i ≠ E → x i e = 0 := fun i hi => lib_x_zero_of_lt heq (hEtop_strict i hi)
    have htop : I.IsTopBid m E e := by
      intro i; by_cases h : i = E
      · rw [h]
      · exact (hEtop_strict i h).le
    have hs := lib_sum_eq_one heq e E htop (hresE E)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ E), Finset.sum_eq_zero] at hs
    · linarith
    · intro i hi; exact h0 i (Finset.ne_of_mem_erase hi)
  -- bids on the incumbent item: only E and J bid
  have hbidT_other : ∀ i, i ≠ E → i ≠ J → I.bid m i t = 0 := by
    intro i h1 h2; rw [hb, hG.val_other_inc i h1 h2, mul_zero]
  have hbidJ : I.bid m J t = m J := by rw [hb, hG.val_inc_inc, mul_one]
  have hbidET : I.bid m E t = m E * ((1 + ε) / I.M) := by rw [hb, hG.val_edge_inc]
  have hxT_other : ∀ i, i ≠ E → i ≠ J → x i t = 0 := by
    intro i h1 h2
    apply lib_x_zero_of_lt heq (i' := J)
    rw [hbidT_other i h1 h2, hbidJ]; linarith [hmge J]
  have hsumT : x E t + x J t = 1 := by
    obtain ⟨i, hi⟩ : ∃ i, I.IsTopBid m i t := by
      haveI : Nonempty N := ⟨E⟩; exact I.lib_exists_top m t
    have hs := lib_sum_eq_one heq t i hi (hresT i)
    rw [Fintype.sum_eq_add E J hne (fun i hi => hxT_other i hi.1 hi.2)] at hs
    exact hs
  -- E's value and payment
  have hvalE : ∑ j, x E j * I.val E j = (1 + ε) + x E t * ((1 + ε) / I.M) := by
    rw [Fintype.sum_eq_add e t hG.items_ne (fun j hj => by rw [hG.val_edge_rest j hj.1 hj.2, mul_zero]),
      hxEe, hG.val_edge_edge, hG.val_edge_inc, one_mul]
  have hpayE : ∑ j, x E j * I.price m E j = I.price m E e + x E t * I.price m E t := by
    rw [Fintype.sum_eq_add e t hG.items_ne
      (fun j hj => lib_pay_zero_of_val_zero heq (hG.val_edge_rest j hj.1 hj.2)), hxEe, one_mul]
  have hpE_ge : ∀ σ, m (c σ) / I.M ≤ I.price m E e := by
    intro σ; rw [hprE]
    have := I.lib_bid_le_highestOther m (hG.edge_ne_c σ) e
    rwa [hb, hG.val_c_edge σ, mul_one_div] at this
  have hpT_ge : m J ≤ I.price m E t := by
    rw [hprT]; have := I.lib_bid_le_highestOther m hne.symm t; rwa [hbidJ] at this
  constructor
  · intro hM2 ⟨σ, hσ⟩
    have hros := lib_ros heq E
    rw [hvalE, hpayE] at hros
    have h1 : 1 ≤ I.price m E e := by have := hpE_ge σ; rw [hσ, div_self hMpos.ne'] at this; exact this
    have h2 : x E t * 1 ≤ x E t * I.price m E t :=
      mul_le_mul_of_nonneg_left (le_trans (hmge J) hpT_ge) (hxn E t)
    have h3 : (1 + ε) / I.M ≤ 1 / 2 := by
      rw [div_le_iff₀ hMpos]; linarith
    have h4 : x E t * ((1 + ε) / I.M) ≤ x E t * (1 / 2) := mul_le_mul_of_nonneg_left h3 (hxn E t)
    have hy : x E t ≤ 2 * ε := by linarith
    linarith
  · intro hlow
    by_contra hneq
    have hlt : x E t < 1 := lt_of_le_of_ne (lib_x_le_one heq E t) hneq
    have hJpos : 0 < x J t := by linarith
    -- J's RoS forces E's bid on t to be at most 1
    have hJtop := lib_top_of_pos heq hJpos
    have hpJ : I.bid m E t ≤ I.price m J t := by rw [hprT]; exact I.lib_bid_le_highestOther m hne t
    have hrosJ := lib_ros heq J
    have hvalJ : ∑ j, x J j * I.val J j = x J t := by
      rw [Fintype.sum_eq_single t (fun j hj => by rw [hG.val_inc_rest j hj, mul_zero]), hG.val_inc_inc,
        mul_one]
    have hpayJ : x J t * I.price m J t ≤ ∑ j, x J j * I.price m J j :=
      Finset.single_le_sum (f := fun j => x J j * I.price m J j)
        (fun j _ => mul_nonneg (hxn J j) (lib_price_nonneg m J j)) (Finset.mem_univ t)
    rw [hvalJ] at hrosJ
    have hpJle : I.price m J t ≤ 1 := by
      have : x J t * I.price m J t ≤ x J t * 1 := by linarith
      exact le_of_mul_le_mul_left this hJpos
    have hEbid_le : m E * ((1 + ε) / I.M) ≤ 1 := by rw [← hbidET]; linarith
    have hEltM : m E ≠ I.M := by
      intro h; rw [h, mul_div_cancel₀ _ hMpos.ne'] at hEbid_le; linarith
    have hpac := lib_pacing heq E hEltM
    rw [hvalE, hpayE] at hpac
    -- price paid by E on t is at most 1 when E wins part of it
    have hpT_le : x E t * I.price m E t ≤ x E t * 1 := by
      rcases (hxn E t).lt_or_eq with hpos | hzero
      · apply mul_le_mul_of_nonneg_left _ (hxn E t)
        have hEtop := lib_top_of_pos heq hpos
        rw [hprT]
        apply I.lib_highestOther_le m E t zero_le_one
        intro i hi
        by_cases hiJ : i = J
        · rw [hiJ]; exact le_trans (hEtop J) (by rw [hbidET]; exact hEbid_le)
        · rw [hbidT_other i hi hiJ]; exact zero_le_one
      · rw [← hzero]; simp
    have hpe_le1 : I.price m E e ≤ 1 := by
      rw [hprE]; exact I.lib_highestOther_le m E e zero_le_one (fun i hi => hbidE_le i hi)
    have hpe_le2 : I.price m E e ≤ (1 + ε) / I.M := by
      rw [hprE]; apply I.lib_highestOther_le m E e (by positivity)
      intro i hi
      by_cases hc : ∃ σ, i = c σ
      · obtain ⟨σ, rfl⟩ := hc
        rw [hb, hG.val_c_edge σ, mul_one_div]
        exact div_le_div_of_nonneg_right (hlow σ) hMpos.le
      · push Not at hc
        rw [hb, hG.val_other_edge i hi hc, mul_zero]; positivity
    have hyle := lib_x_le_one heq E t
    have hy0 := hxn E t
    by_cases hcase : (1 + ε) / I.M ≤ 1
    · have : x E t * ((1 + ε) / I.M) ≤ x E t * 1 := mul_le_mul_of_nonneg_left hcase hy0
      nlinarith
    · push Not at hcase
      have : x E t * 1 ≤ x E t * ((1 + ε) / I.M) := mul_le_mul_of_nonneg_left hcase.le hy0
      linarith
