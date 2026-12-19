-- Prove2me | solution 1 for MultidimBFM.corollary_3_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:19:23.080557+00:00
-- url     : https://prove2.me/submissions/914048c4-3406-4993-9520-3458dd94e5dc

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism
open MultidimBFM

open Finset

private abbrev own1 (n : ℕ) : Fin n → Fin 1 := fun _ => 0
private noncomputable def scaled {n : ℕ} (v : CostFn n) (t : ℝ) : Profile n 1 :=
  fun _ S => v S * t

private theorem group1 {n : ℕ} (i : Fin 1) : G (own1 n) i = univ := by
  ext j
  simp [G, Subsingleton.elim (own1 n j) i]

private theorem scaled_add {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (t : ℝ) (ht : 0 ≤ t) :
    InClass (additiveCostClass (own1 n)) (scaled (fun S => ∑ i ∈ S, a i) t) := by
  intro i
  refine ⟨fun e => a e * t, fun e => mul_nonneg (ha e) ht, fun S => ?_⟩
  simp [group1, scaled, sum_mul]

private theorem scaled_opt {n : ℕ} (v : CostFn n) (t B : ℝ) (S) (hS : v S * t ≤ B) :
    v S ≤ optAlg (own1 n) v B (scaled v t) := by
  let F := univ.filter (fun S => totalCost (own1 n) (scaled v t) S ≤ B)
  have hm : S ∈ F := mem_filter.mpr ⟨mem_univ _, by simpa [totalCost, scaled, group1]⟩
  rw [optAlg, fmax, dif_pos (show F.Nonempty from ⟨_, hm⟩)]
  exact le_sup' v hm

private theorem bayesian {n : ℕ} (hn : 0 < n) (v : CostFn n) (C : Fin 1 → Set (CostFn n))
    (B R : ℝ) (hB : 0 < B) (hR : 0 < R) (t : ℕ → ℝ)
    (hlast : ∀ {j}, n ≤ j → t j = 0)
    (hprice : ∀ j < n, 0 < t j ∧ t (j+1) < t j)
    (hvalid : ∀ j < n, InClass C (scaled v (t j)))
    (hopt : B ≤ R * ∑ j ∈ range n, (t j - t (j+1)) * optAlg (own1 n) v B (scaled v (t j))) :
    ∃ D : Prior n 1 (Fin n), IsDistribution D.w ∧ (∀ j, InClass C (D.prof j)) ∧
      0 < ∑ j, D.w j * optAlg (own1 n) v B (D.prof j) ∧
      ∀ M : LotteryMech n 1, M.IsBayesianBF (own1 n) C B D →
        ∑ j, D.w j * M.expValue v (D.prof j) ≤ R * ∑ j, D.w j * optAlg (own1 n) v B (D.prof j) := by
  classical
  let d (j : ℕ) := t j - t (j+1)
  let c (j : ℕ) := scaled v (t j)
  let Z := ∑ j : Fin n, d j
  have hd (j : Fin n) : 0 < d j := sub_pos.mpr (hprice j j.isLt).2
  have hz : 0 < Z := sum_pos (fun j _ => hd j) ⟨⟨0, hn⟩, mem_univ _⟩
  let D : Prior n 1 (Fin n) := ⟨fun j => d j / Z, fun j => c j⟩
  have hw (j : Fin n) : 0 < D.w j := div_pos (hd j) hz
  have av (f : Profile n 1 → ℝ) : (∑ j, D.w j * f (D.prof j)) =
      (∑ j ∈ range n, d j * f (c j)) / Z := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => d j * f (c j)) n, sum_div]
    apply sum_congr rfl
    intro j _
    exact div_mul_eq_mul_div _ _ _
  have bound : B / Z ≤ R * ∑ j, D.w j * optAlg (own1 n) v B (D.prof j) := by
    rw [av (optAlg (own1 n) v B), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hopt hz.le
  refine ⟨D, ⟨fun j => (hw j).le, ?_⟩, fun j => hvalid _ j.isLt,
    pos_of_mul_pos_right ((div_pos hB hz).trans_le bound) hR.le, ?_⟩
  · change ∑ j : Fin n, d j / Z = 1
    rw [← sum_div]
    exact div_self hz.ne'
  intro M hM
  let u := fun j => M.expUtility (own1 n) 0 (c j 0) (c j)
  let q := fun j => M.expValue v (c j)
  have util (i j) : M.expUtility (own1 n) 0 (c i 0) (c j) =
      M.expPayment (c j) - t i * q j := by
    unfold q LotteryMech.expPayment LotteryMech.expUtility LotteryMech.expValue
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    simp only [group1, inter_univ, Fin.sum_univ_one]
    change M.prob (c j) S * (M.pay (c j) S 0 - v S * t i) = _
    ring
  have hu (j) : u j = M.expPayment (c j) - t j * q j := util j j
  have truth (i j : ℕ) (hi : i < n) (hj : j < n) :
      M.expUtility (own1 n) 0 (c i 0) (c j) ≤ u i := by
    let F := univ.filter fun l => D.prof l 0 = c i 0
    have hm : (⟨i, hi⟩ : Fin n) ∈ F := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hpos : 0 < ∑ l ∈ F, D.w l := sum_pos (fun l _ => hw l) ⟨_, hm⟩
    have ht := hM.2.2.2.2.2 0 (c i 0) (c j 0) (hvalid j hj 0)
    apply le_of_mul_le_mul_left _ hpos
    rw [sum_mul, sum_mul]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (ht.trans (le_of_eq (sum_congr rfl ?_)))
    · intro l _
      have hup : Function.update (D.prof l) 0 (c j 0) = c j := by
        funext r; rw [Subsingleton.elim r 0, Function.update_self]
      rw [hup]
    · intro l hl
      have he : D.prof l = c i := by
        funext r; rw [Subsingleton.elim r 0]; exact (mem_filter.mp hl).2
      rw [he]
  have hzero : 0 ≤ u 0 := by
    let j : Fin n := ⟨0, hn⟩
    apply sum_nonneg
    intro S _
    have hp := (hM.2.2.1 (c 0) (hvalid 0 hn)).1 S
    rcases hp.eq_or_lt with he | hlt
    · rw [← he, zero_mul]
    · exact mul_nonneg hp (sub_nonneg.mpr (hM.2.2.2.1 j (hw j) S hlt 0))
  let U := fun j => if j < n then u j else B
  have step (j) (hj : j ∈ range n) : d j * M.expValue v (c j) ≤ U (j+1) - U j := by
    have hj' := mem_range.mp hj
    change (t j - t (j+1)) * q j ≤ _
    simp only [U, if_pos hj']
    split
    · rename_i hij
      have hh := truth (j+1) j hij hj'
      rw [util] at hh
      linarith [hu j]
    · rename_i hij
      have hb : M.expPayment (c j) ≤ B := hM.2.2.2.2.1 ⟨j, hj'⟩ (hw _)
      have ht : t (j+1) = 0 := hlast (by omega)
      rw [ht]
      linarith [hu j]
  have hsum := sum_le_sum step
  rw [sum_range_sub U] at hsum
  simp only [U, lt_self_iff_false, if_false, if_pos hn] at hsum
  rw [av (M.expValue v)]
  exact (div_le_div_of_nonneg_right (hsum.trans (sub_le_self _ hzero)) hz.le).trans bound

private theorem logBound (n : ℕ) (hn : 0 < n) :
    1 + Real.log n ≤ 4 * ∑ j ∈ range n, 1 / ((j : ℝ) + 2) := by
  have aux (j : ℕ) : Real.log (↑(j + 1) + 1) - Real.log (↑j + 1) ≤ 2 * (1 / (↑j + 2)) := by
    push_cast
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx := sum_le_sum (s := range n) (fun j _ => aux j)
  rw [sum_range_sub (fun j : ℕ => Real.log (↑j + 1)), ← mul_sum] at hx
  simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero] at hx
  have hy := Real.log_le_log (Nat.cast_pos.mpr hn) (show (n : ℝ) ≤ n + 1 by linarith)
  have hz := single_le_sum (f := fun j : ℕ => 1 / ((j : ℝ) + 2))
    (fun j _ => by positivity) (mem_range.mpr hn)
  simp only [Nat.cast_zero, zero_add] at hz
  linarith

theorem solution :
    (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (owner : Fin n → Fin k)
      (v : Finset (Fin n) → ℝ), IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
      ∃ (m : ℕ) (D : Prior n k (Fin m)), IsDistribution D.w ∧
        (∀ j, InClass (additiveCostClass owner) (D.prof j)) ∧
        0 < ∑ j, D.w j * optAlg owner v B (D.prof j) ∧
        ∀ M : LotteryMech n k, M.IsBayesianBF owner (additiveCostClass owner) B D →
          ∑ j, D.w j * M.expValue v (D.prof j) ≤
            (1 + ε) / n * ∑ j, D.w j * optAlg owner v B (D.prof j)) ∧
    (∃ Cst : ℝ, 0 < Cst ∧ ∀ n : ℕ, 0 < n → ∃ (k : ℕ) (owner : Fin n → Fin k)
      (v : Finset (Fin n) → ℝ), IsValuation v ∧ IsAdditive v ∧ ∃ B : ℝ, 0 < B ∧
      ∃ (m : ℕ) (D : Prior n k (Fin m)), IsDistribution D.w ∧
        (∀ j, InClass (fun i => {c ∈ additiveCostClass owner i | ∀ e, c {e} ≤ B}) (D.prof j)) ∧
        0 < ∑ j, D.w j * optAlg owner v B (D.prof j) ∧
        ∀ M : LotteryMech n k,
          M.IsBayesianBF owner (fun i => {c ∈ additiveCostClass owner i | ∀ e, c {e} ≤ B}) B D →
          ∑ j, D.w j * M.expValue v (D.prof j) ≤
            Cst * (∑ j, D.w j * optAlg owner v B (D.prof j)) / (1 + Real.log n)) := by
  classical
  constructor
  · intro n hn ε hε
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let r := ε / (1 + ε)
    have hr : 0 < r := by unfold r; positivity
    have hr' : r < 1 := by unfold r; rw [div_lt_iff₀ (by positivity)]; linarith
    let a : Fin n → ℝ := fun j => (r ^ (j : ℕ))⁻¹
    have ha (i) : 0 ≤ a i := by unfold a; positivity
    let v : CostFn n := fun S => ∑ i ∈ S, a i
    let t (j : ℕ) := if j < n then r ^ j else 0
    have he (j : ℕ) (hj : j < n) : t j = r ^ j := if_pos hj
    have he' (j : ℕ) : t (j+1) ≤ r ^ j * r := by
      unfold t; split
      · rw [pow_succ]
      · positivity
    have hp (j) (hj : j < n) : 0 < t j ∧ t (j+1) < t j := by
      rw [he j hj]
      exact ⟨by positivity, (he' j).trans_lt (mul_lt_of_lt_one_right (by positivity) hr')⟩
    let R := (1 + ε) / n
    have hR : 0 < R := by unfold R; positivity
    refine ⟨1, own1 n, v, ⟨by simp [v], fun S => sum_nonneg fun i _ => ha i⟩,
      ⟨a, fun _ => rfl⟩, 1, one_pos, n, ?_⟩
    apply bayesian hn v _ 1 R one_pos hR t (fun h => if_neg h.not_gt) hp
      (fun j hj => scaled_add a ha _ (hp j hj).1.le)
    have hl (j : ℕ) (hj : j ∈ range n) : 1 / (1 + ε) ≤
        (t j - t (j+1)) * optAlg (own1 n) v 1 (scaled v (t j)) := by
      have hj' := mem_range.mp hj
      let i : Fin n := ⟨j, hj'⟩
      have hv : v {i} = (r ^ j)⁻¹ := by simp [v, a, i]
      have ho := scaled_opt v (t j) 1 {i} (by rw [hv, he j hj', inv_mul_cancel₀ (by positivity)])
      rw [hv] at ho
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr (hp j hj').2.le))
      rw [he j hj']
      apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_left (he' j) (r ^ j))
        (by positivity : 0 ≤ (r ^ j)⁻¹))
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have hrx : 1 / (1 + ε) = 1 - r := by unfold r; field_simp; ring
      rw [hrx]
      exact le_of_eq (by ring)
    have hs := sum_le_sum hl
    rw [sum_const, card_range, nsmul_eq_mul] at hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hR.le)
    unfold R
    field_simp
    exact le_rfl
  · refine ⟨4, by norm_num, ?_⟩
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < 1 + Real.log n := by linarith [Real.log_nonneg hn1]
    let v : CostFn n := fun S => S.card
    let C := fun i => {c ∈ additiveCostClass (own1 n) i | ∀ e, c {e} ≤ 1}
    let t (j : ℕ) := if j < n then 1 / ((j : ℝ) + 1) else 0
    have he (j : ℕ) (hj : j < n) : t j = 1 / ((j : ℝ) + 1) := if_pos hj
    have he' (j : ℕ) : t (j+1) ≤ 1 / ((j : ℝ) + 2) := by
      unfold t
      split
      · push_cast; rw [add_assoc, one_add_one_eq_two]
      · positivity
    have hp (j) (hj : j < n) : 0 < t j ∧ t (j+1) < t j := by
      rw [he j hj]
      exact ⟨by positivity, (he' j).trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))⟩
    have hv (j) (hj : j < n) : InClass C (scaled v (t j)) := by
      intro i
      refine ⟨⟨fun _ => t j, fun _ => (hp j hj).1.le,
        fun S => by simp [scaled, v, group1]⟩, fun e => ?_⟩
      simp only [scaled, v, card_singleton, Nat.cast_one, one_mul, he j hj]
      rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) j]
    let R := 4 / (1 + Real.log n)
    have hR : 0 < R := by unfold R; positivity
    have hb : 1 ≤ R * ∑ j ∈ range n,
        (t j - t (j+1)) * optAlg (own1 n) v 1 (scaled v (t j)) := by
      have hl (j : ℕ) (hj : j ∈ range n) : 1 / ((j : ℝ) + 2) ≤
          (t j - t (j+1)) * optAlg (own1 n) v 1 (scaled v (t j)) := by
        have hj' := mem_range.mp hj
        obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
          (n := j + 1) (by simpa using Nat.succ_le_of_lt hj')
        have hv' : v S = (j : ℝ) + 1 := by simp [v, hs]
        have ho := scaled_opt v (t j) 1 S (by rw [hv', he j hj', mul_one_div,
          div_self (by positivity)])
        rw [hv'] at ho
        refine le_trans ?_ (mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr (hp j hj').2.le))
        rw [he j hj']
        apply le_trans _ (mul_le_mul_of_nonneg_right (sub_le_sub_left (he' j) _)
          (by positivity : 0 ≤ (j : ℝ) + 1))
        field_simp
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum hl) hR.le)
      rw [show R = 4 / (1 + Real.log n) from rfl, div_mul_eq_mul_div, le_div_iff₀ hlog, one_mul]
      exact logBound n hn
    obtain ⟨D, hd, hclass, ho, hval⟩ := bayesian hn v C 1 R one_pos hR t
      (fun h => if_neg h.not_gt) hp hv hb
    refine ⟨1, own1 n, v, ⟨by simp [v], fun S => by unfold v; positivity⟩,
      ⟨fun _ => 1, by intro S; simp [v]⟩, 1, one_pos, n, D, hd, hclass, ho, ?_⟩
    intro M hM
    rw [← div_mul_eq_mul_div]
    exact hval M hM
