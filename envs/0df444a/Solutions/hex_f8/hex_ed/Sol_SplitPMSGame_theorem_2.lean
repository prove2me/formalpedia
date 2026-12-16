-- Prove2me | solution 1 for SplitPMSGame.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T15:24:59.626481+00:00
-- url     : https://prove2.me/submissions/43084308-90d1-49af-a105-a4b46fccf487

import Mathlib
import Definitions.hex_7d.hex_ca.Def_SplitPMSGame_IsCoreAlloc
import Definitions.hex_7d.hex_15.Def_SplitPMSGame_unitGame
import Theorems.hex_46.hex_01.Thm_SplitPMSGame_core_properties
import Theorems.hex_cd.hex_06.Thm_SplitPMSGame_observation_2
import Theorems.hex_1c.hex_69.Thm_SplitPMSGame_proposition_A_1

open SplitPMSGame
open scoped Pointwise

private lemma sum_range_sub_nat (b : ℕ) :
    ∑ i ∈ Finset.range b, ((b - i : ℕ) : ℝ) = (b : ℝ) * ((b : ℝ) + 1) / 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ']
    have hsub : ∀ i ∈ Finset.range b, ((b + 1 - (i + 1) : ℕ) : ℝ) = ((b - i : ℕ) : ℝ) := by
      intro i _
      simp
    rw [Finset.sum_congr rfl hsub, ih]
    simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    ring

private lemma sort_replicate_zero_one (a b : ℕ) :
    (Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ)).sort =
      List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ) := by
  set L : List ℝ := List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)
  have hcoe : (↑L : Multiset ℝ) = Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ) := by
    exact (Multiset.coe_add (List.replicate a (0 : ℝ)) (List.replicate b (1 : ℝ))).symm
  rw [← hcoe]
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
  · exact Multiset.pairwise_sort _ _
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro x hx y hy
      rw [List.mem_replicate] at hx hy
      rw [hx.2, hy.2]
      norm_num
  · rw [← Multiset.coe_eq_coe]
    exact Multiset.sort_eq _ _

private lemma sptCost_replicate_zero_one (a b : ℕ) (V : ℝ) :
    sptCost (Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ)) V =
      (b : ℝ) * ((b : ℝ) + 1) / (2 * V) := by
  unfold sptCost
  rw [sort_replicate_zero_one]
  have hcard : (Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ)).card = a + b := by
    simp
  rw [hcard, Finset.sum_range_add]
  have h1 :
      ∑ k ∈ Finset.range a,
        ((a + b - k : ℕ) : ℝ) * (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD k 0 = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have hget : (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hk]),
        List.getElem?_replicate]
      simp [hk]
    rw [hget, mul_zero]
  have h2 :
      ∑ i ∈ Finset.range b,
        ((a + b - (a + i) : ℕ) : ℝ) *
          (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD (a + i) 0 =
        (b : ℝ) * ((b : ℝ) + 1) / 2 := by
    have hcongr : ∀ i ∈ Finset.range b,
        ((a + b - (a + i) : ℕ) : ℝ) *
          (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD (a + i) 0 =
        ((b - i : ℕ) : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hget : (List.replicate a (0 : ℝ) ++ List.replicate b (1 : ℝ)).getD (a + i) 0 = 1 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
          List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_replicate]
        simp [hi]
      rw [hget, mul_one, Nat.add_sub_add_left]
    rw [Finset.sum_congr rfl hcongr, sum_range_sub_nat]
  rw [h1, zero_add, h2]
  ring

private lemma unitGame_eq (z u : ℕ) (S : Finset (Fin (z + u))) :
    unitGame z u S =
      let a := (S.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card
      let b := (S.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card
      (b : ℝ) * ((b : ℝ) + 1) / (2 * ((a : ℝ) + (b : ℝ))) := by
  dsimp only
  set a := (S.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card
  set b := (S.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card
  unfold unitGame pmsCost
  have hjobs : jobsOf id S = S := by
    ext k
    simp [jobsOf]
  rw [hjobs]
  have hab : a + b = S.card := Finset.card_filter_add_card_filter_not _
  have hspd : speed (fun _ : Fin (z + u) => (1 : ℚ)) S = (a : ℝ) + (b : ℝ) := by
    unfold speed
    simp only [Rat.cast_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hab.symm
  rw [hspd]
  have hmap : S.val.map (fun k : Fin (z + u) => if (k : ℕ) < z then (0 : ℝ) else 1) =
      Multiset.replicate a (0 : ℝ) + Multiset.replicate b (1 : ℝ) := by
    have hsplit : S.val =
        (S.filter (fun k : Fin (z + u) => (k : ℕ) < z)).val +
        (S.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).val := by
      simpa [Finset.filter_val] using (Multiset.filter_add_not (fun k : Fin (z + u) => (k : ℕ) < z) S.val).symm
    rw [hsplit, Multiset.map_add]
    congr 1
    · have hconst : ∀ k ∈ (S.filter (fun k : Fin (z + u) => (k : ℕ) < z)).val,
          (if (k : ℕ) < z then (0 : ℝ) else 1) = 0 := by
        intro k hk
        rw [Finset.mem_val, Finset.mem_filter] at hk
        simp [hk.2]
      rw [Multiset.map_congr rfl hconst, Multiset.map_const']
      rfl
    · have hconst : ∀ k ∈ (S.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).val,
          (if (k : ℕ) < z then (0 : ℝ) else 1) = 1 := by
        intro k hk
        rw [Finset.mem_val, Finset.mem_filter] at hk
        simp [hk.2]
      rw [Multiset.map_congr rfl hconst, Multiset.map_const']
      rfl
  rw [hmap, sptCost_replicate_zero_one]

private lemma card_filter_lt_univ (z u : ℕ) :
    (Finset.univ.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card = z := by
  have heq : (Finset.univ.filter (fun k : Fin (z + u) => (k : ℕ) < z)) =
      Finset.univ.map ⟨Fin.castAdd u, Fin.castAdd_injective z u⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hk
      exact ⟨⟨k.1, hk⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.2
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_filter_not_lt_univ (z u : ℕ) :
    (Finset.univ.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card = u := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (z + u)))) (p := fun k : Fin (z + u) => (k : ℕ) < z)
  rw [card_filter_lt_univ, Finset.card_fin] at h
  omega

private lemma cUnit_eq (z u : ℕ) :
    cUnit z u = (u : ℝ) * ((u : ℝ) + 1) / (2 * ((z : ℝ) + (u : ℝ))) := by
  unfold cUnit
  rw [unitGame_eq]
  simp only [card_filter_lt_univ, card_filter_not_lt_univ]

private lemma sum_symAlloc (z u : ℕ) (α β : ℝ) (S : Finset (Fin (z + u))) :
    ∑ k ∈ S, symAlloc z u α β k =
      ((S.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card : ℝ) * α +
      ((S.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card : ℝ) * β := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k : Fin (z + u) => (k : ℕ) < z)]
  congr 1
  · calc ∑ x ∈ S.filter (fun k : Fin (z + u) => (k : ℕ) < z), symAlloc z u α β x
        = ∑ _x ∈ S.filter (fun k : Fin (z + u) => (k : ℕ) < z), α := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mem_filter] at hx
            simp [symAlloc, hx.2]
      _ = ((S.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card : ℝ) * α := by
            simp
  · calc ∑ x ∈ S.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z), symAlloc z u α β x
        = ∑ _x ∈ S.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z), β := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [Finset.mem_filter] at hx
            simp [symAlloc, hx.2]
      _ = ((S.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card : ℝ) * β := by
            simp

private lemma sum_symAlloc_univ (z u : ℕ) (α β : ℝ) :
    ∑ k : Fin (z + u), symAlloc z u α β k = (z : ℝ) * α + (u : ℝ) * β := by
  rw [sum_symAlloc, card_filter_lt_univ, card_filter_not_lt_univ]

private lemma alpha1_beta1_eff (z u : ℕ) (hz : 1 ≤ z) (hu : 1 ≤ u) :
    (z : ℝ) * alpha1 z u + (u : ℝ) * beta1 z u = cUnit z u := by
  rw [cUnit_eq]
  unfold alpha1 beta1
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h1 : (u : ℝ) + (z : ℝ) ≠ 0 := by linarith
  have h2 : (u : ℝ) + (z : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (z : ℝ) + (u : ℝ) ≠ 0 := by linarith
  field_simp
  ring

private lemma alpha2_beta2_eff (z u : ℕ) (hz : 1 ≤ z) (hu : 1 ≤ u) :
    (z : ℝ) * alpha2 z u + (u : ℝ) * beta2 z u = cUnit z u := by
  rw [cUnit_eq]
  unfold alpha2 beta2
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h0 : (z : ℝ) ≠ 0 := by linarith
  have h1 : (u : ℝ) + (z : ℝ) ≠ 0 := by linarith
  have h2 : (u : ℝ) + (z : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (z : ℝ) + (u : ℝ) ≠ 0 := by linarith
  field_simp
  ring

private lemma alpha1_beta1_core (z u : ℕ) (hz : 1 ≤ z) (hu : 1 ≤ u) :
    IsCoreAlloc (unitGame z u) Finset.univ (symAlloc z u (alpha1 z u) (beta1 z u)) := by
  refine ⟨?_, ?_⟩
  · rw [sum_symAlloc_univ]
    exact alpha1_beta1_eff z u hz hu
  · intro T _
    rw [sum_symAlloc, unitGame_eq]
    dsimp only
    set a := (T.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card
    set b := (T.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card
    have ha : a ≤ z := by
      calc a ≤ (Finset.univ.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))
        _ = z := card_filter_lt_univ z u
    have hb : b ≤ u := by
      calc b ≤ (Finset.univ.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))
        _ = u := card_filter_not_lt_univ z u
    have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
    have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have ha' : (a : ℝ) ≤ z := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ u := by exact_mod_cast hb
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    by_cases hb0 : b = 0
    · simp only [hb0, Nat.cast_zero, zero_mul, add_zero, zero_div]
      unfold alpha1
      have hden : 0 < 2 * ((u : ℝ) + z) * ((u : ℝ) + z - 1) := by nlinarith
      have hnum : -((u : ℝ) * ((u : ℝ) + 1)) ≤ 0 := by nlinarith
      have hα : -((u : ℝ) * ((u : ℝ) + 1)) / (2 * ((u : ℝ) + z) * ((u : ℝ) + z - 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum hden.le
      nlinarith
    · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
      have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      unfold alpha1 beta1
      have hd1 : 0 < (a : ℝ) + b := by linarith
      have hd2 : 0 < (u : ℝ) + z := by linarith
      have hd3 : 0 < (u : ℝ) + z - 1 := by linarith
      have hden : 0 < 2 * ((a : ℝ) + b) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) := by positivity
      suffices hD :
          0 ≤ (b : ℝ) * ((b : ℝ) + 1) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) +
              (a : ℝ) * ((a : ℝ) + b) * ((u : ℝ) * ((u : ℝ) + 1)) -
              (b : ℝ) * ((a : ℝ) + b) * (((u : ℝ) + 1) * ((u : ℝ) + 2 * z - 1)) by
        rw [← sub_nonneg]
        have heq : (b : ℝ) * ((b : ℝ) + 1) / (2 * ((a : ℝ) + b)) -
            ((a : ℝ) * (-((u : ℝ) * ((u : ℝ) + 1)) / (2 * ((u : ℝ) + z) * ((u : ℝ) + z - 1))) +
             (b : ℝ) * (((u : ℝ) + 1) * ((u : ℝ) + 2 * z - 1) /
               (2 * ((u : ℝ) + z) * ((u : ℝ) + z - 1)))) =
            ((b : ℝ) * ((b : ℝ) + 1) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) +
              (a : ℝ) * ((a : ℝ) + b) * ((u : ℝ) * ((u : ℝ) + 1)) -
              (b : ℝ) * ((a : ℝ) + b) * (((u : ℝ) + 1) * ((u : ℝ) + 2 * z - 1))) /
              (2 * ((a : ℝ) + b) * ((u : ℝ) + z) * ((u : ℝ) + z - 1)) := by
          field_simp
          ring
        rw [heq]
        exact div_nonneg hD hden.le
      by_cases hbu : b = u
      · rw [hbu]
        have hfac :
            (u : ℝ) * ((u : ℝ) + 1) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) +
              (a : ℝ) * ((a : ℝ) + u) * ((u : ℝ) * ((u : ℝ) + 1)) -
              (u : ℝ) * ((a : ℝ) + u) * (((u : ℝ) + 1) * ((u : ℝ) + 2 * z - 1)) =
            (u : ℝ) * ((u : ℝ) + 1) * ((z : ℝ) - a) * ((z : ℝ) - 1 - a) := by ring
        rw [hfac]
        have hprod : 0 ≤ ((z : ℝ) - a) * ((z : ℝ) - 1 - a) := by
          rcases Nat.eq_or_lt_of_le ha with haeq | hlt
          · rw [haeq]; simp
          · have hle : (a : ℝ) + 1 ≤ z := by exact_mod_cast hlt
            nlinarith
        have hbu0 : 0 ≤ (u : ℝ) * ((u : ℝ) + 1) := by positivity
        nlinarith
      · have hbu_lt : (b : ℝ) + 1 ≤ u := by
          have : b < u := lt_of_le_of_ne hb hbu
          exact_mod_cast this
        have hpos : 0 < 4 * (u : ℝ) * ((u : ℝ) + 1) := by positivity
        have hid :
            4 * (u : ℝ) * ((u : ℝ) + 1) *
              ((b : ℝ) * ((b : ℝ) + 1) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) +
                (a : ℝ) * ((a : ℝ) + b) * ((u : ℝ) * ((u : ℝ) + 1)) -
                (b : ℝ) * ((a : ℝ) + b) * (((u : ℝ) + 1) * ((u : ℝ) + 2 * z - 1))) =
            (2 * (u : ℝ) * ((u : ℝ) + 1) * a - (b : ℝ) * ((u : ℝ) + 1) * (2 * z - 1)) ^ 2 +
              (b : ℝ) * ((u : ℝ) + 1) *
                (4 * ((u : ℝ) - b) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) -
                  (b : ℝ) * ((u : ℝ) + 1)) := by ring
        have hsq : 0 ≤ (2 * (u : ℝ) * ((u : ℝ) + 1) * a -
            (b : ℝ) * ((u : ℝ) + 1) * (2 * z - 1)) ^ 2 := sq_nonneg _
        have hbr : 0 ≤ 4 * ((u : ℝ) - b) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) -
            (b : ℝ) * ((u : ℝ) + 1) := by
          have h12 : (u : ℝ) + 1 ≤ ((u : ℝ) - b) * ((u : ℝ) + z) := by nlinarith
          have h123 : (b : ℝ) * ((u : ℝ) + 1) ≤
              (((u : ℝ) - b) * ((u : ℝ) + z)) * ((u : ℝ) + z - 1) := by
            have h3 : (b : ℝ) ≤ (u : ℝ) + z - 1 := by linarith
            nlinarith
          nlinarith
        have hmul : 0 ≤ 4 * (u : ℝ) * ((u : ℝ) + 1) *
            ((b : ℝ) * ((b : ℝ) + 1) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) +
              (a : ℝ) * ((a : ℝ) + b) * ((u : ℝ) * ((u : ℝ) + 1)) -
              (b : ℝ) * ((a : ℝ) + b) * (((u : ℝ) + 1) * ((u : ℝ) + 2 * z - 1))) := by
          rw [hid]
          exact add_nonneg hsq (mul_nonneg (by positivity) hbr)
        exact nonneg_of_mul_nonneg_right hmul hpos

private lemma alpha2_beta2_core (z u : ℕ) (hz : 1 ≤ z) (hu : 1 ≤ u) :
    IsCoreAlloc (unitGame z u) Finset.univ (symAlloc z u (alpha2 z u) (beta2 z u)) := by
  refine ⟨?_, ?_⟩
  · rw [sum_symAlloc_univ]
    exact alpha2_beta2_eff z u hz hu
  · intro T _
    rw [sum_symAlloc, unitGame_eq]
    dsimp only
    set a := (T.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card
    set b := (T.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card
    have ha : a ≤ z := by
      calc a ≤ (Finset.univ.filter (fun k : Fin (z + u) => (k : ℕ) < z)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))
        _ = z := card_filter_lt_univ z u
    have hb : b ≤ u := by
      calc b ≤ (Finset.univ.filter (fun k : Fin (z + u) => ¬ (k : ℕ) < z)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))
        _ = u := card_filter_not_lt_univ z u
    have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
    have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have ha' : (a : ℝ) ≤ z := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ u := by exact_mod_cast hb
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    by_cases hb0 : b = 0
    · simp only [hb0, Nat.cast_zero, zero_mul, add_zero, zero_div]
      unfold alpha2
      have hden1 : 0 < 2 * (z : ℝ) * ((u : ℝ) + z) := by nlinarith
      have hden2 : 0 < (u : ℝ) + z - 1 := by linarith
      have hden : 0 < 2 * (z : ℝ) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) := mul_pos hden1 hden2
      have hnum1 : 0 ≤ ((u : ℝ) - 1) * ((z : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      have hnum : -((u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1)) ≤ 0 := by
        have : 0 ≤ (u : ℝ) * (((u : ℝ) - 1) * ((z : ℝ) - 1)) := mul_nonneg (by linarith) hnum1
        linarith
      have hα : -((u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1)) /
          (2 * (z : ℝ) * ((u : ℝ) + z) * ((u : ℝ) + z - 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum hden.le
      nlinarith
    · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
      have hb1' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      by_cases hz1 : z = 1
      · subst hz1
        have hβ : beta2 1 u = 1 / 2 := proposition_A_1.2.1 u hu
        have hα : alpha2 1 u = 0 := by unfold alpha2; simp
        rw [hα, hβ, mul_zero, zero_add]
        have hd : 0 < 2 * ((a : ℝ) + b) := by linarith
        rw [le_div_iff₀ hd]
        have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha
        nlinarith
      · by_cases hu1 : u = 1
        · subst hu1
          have hbe1 : b = 1 := by omega
          have hα : alpha2 z 1 = 0 := by unfold alpha2; simp
          have hβ : beta2 z 1 = 1 / ((z : ℝ) + 1) := by
            unfold beta2
            have h1 : (z : ℝ) ≠ 0 := by linarith
            have h2 : (1 : ℝ) + (z : ℝ) ≠ 0 := by linarith
            have h3 : (1 : ℝ) + (z : ℝ) - 1 = z := by ring
            have h4 : (1 : ℝ) + 2 * (z : ℝ) - 1 = 2 * z := by ring
            simp only [Nat.cast_one]
            rw [h3, h4]
            field_simp
            ring
          rw [hbe1, hα, hβ]
          simp only [mul_zero, zero_add, Nat.cast_one, one_mul]
          have hd1 : 0 < (a : ℝ) + 1 := by linarith
          rw [show ((1 : ℝ) + 1) / (2 * ((a : ℝ) + 1)) = 1 / ((a : ℝ) + 1) by
            field_simp; ring]
          exact one_div_le_one_div_of_le hd1 (by linarith)
        · have hz2 : 2 ≤ z := by omega
          have hu2 : 2 ≤ u := by omega
          have hz2' : (2 : ℝ) ≤ z := by exact_mod_cast hz2
          have hu2' : (2 : ℝ) ≤ u := by exact_mod_cast hu2
          unfold alpha2 beta2
          have hden : 0 < 2 * (z : ℝ) * ((a : ℝ) + b) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) := by
            have h1 : 0 < 2 * (z : ℝ) := by linarith
            have h2 : 0 < (a : ℝ) + b := by linarith
            have h3 : 0 < (u : ℝ) + z := by linarith
            have h4 : 0 < (u : ℝ) + z - 1 := by linarith
            exact mul_pos (mul_pos (mul_pos h1 h2) h3) h4
          set D₂ : ℝ :=
            (z : ℝ) * (b : ℝ) * ((b : ℝ) + 1) * ((u : ℝ) + z) * ((u : ℝ) + z - 1) +
              (a : ℝ) * ((a : ℝ) + b) * ((u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1)) -
              (z : ℝ) * (b : ℝ) * ((a : ℝ) + b) * ((u : ℝ) * ((u : ℝ) + 2 * z - 1))
          suffices hD : 0 ≤ D₂ by
            rw [← sub_nonneg]
            have heq : (b : ℝ) * ((b : ℝ) + 1) / (2 * ((a : ℝ) + b)) -
                ((a : ℝ) * (-((u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1)) /
                    (2 * (z : ℝ) * ((u : ℝ) + z) * ((u : ℝ) + z - 1))) +
                 (b : ℝ) * ((u : ℝ) * ((u : ℝ) + 2 * z - 1) /
                    (2 * ((u : ℝ) + z) * ((u : ℝ) + z - 1)))) =
                D₂ / (2 * (z : ℝ) * ((a : ℝ) + b) * ((u : ℝ) + z) * ((u : ℝ) + z - 1)) := by
              dsimp only [D₂]
              have h1 : (z : ℝ) ≠ 0 := by linarith
              have h2 : (a : ℝ) + b ≠ 0 := by linarith
              have h3 : (u : ℝ) + z ≠ 0 := by linarith
              have h4 : (u : ℝ) + z - 1 ≠ 0 := by linarith
              field_simp
              ring
            rw [heq]
            exact div_nonneg hD hden.le
          by_cases hcase : 2 * (z : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) ≤
              (b : ℝ) * (2 * (z : ℝ) ^ 2 + (u : ℝ) - 1)
          · have hsplit :
                D₂ = (z : ℝ) ^ 2 * ((z : ℝ) - 1) * ((u : ℝ) - b) * ((u : ℝ) - 1 - b) +
                  ((z : ℝ) - a) * (u : ℝ) *
                    ((b : ℝ) * (2 * (z : ℝ) ^ 2 + (u : ℝ) - 1) -
                      ((u : ℝ) - 1) * ((z : ℝ) - 1) * ((z : ℝ) + a)) := by
              dsimp only [D₂]
              ring
            rw [hsplit]
            have h1 : 0 ≤ ((u : ℝ) - b) * ((u : ℝ) - 1 - b) := by
              rcases Nat.eq_or_lt_of_le hb with hbeq | hlt
              · rw [hbeq]; simp
              · have hle : (b : ℝ) + 1 ≤ u := by exact_mod_cast hlt
                nlinarith
            have hterm1 : 0 ≤ (z : ℝ) ^ 2 * ((z : ℝ) - 1) * ((u : ℝ) - b) * ((u : ℝ) - 1 - b) := by
              have hc : 0 ≤ (z : ℝ) ^ 2 * ((z : ℝ) - 1) := mul_nonneg (sq_nonneg _) (by linarith)
              have := mul_nonneg hc h1
              linarith
            have h2 : 0 ≤ (b : ℝ) * (2 * (z : ℝ) ^ 2 + (u : ℝ) - 1) -
                ((u : ℝ) - 1) * ((z : ℝ) - 1) * ((z : ℝ) + a) := by
              have hza : (z : ℝ) + a ≤ 2 * z := by linarith
              have hpos : 0 ≤ ((u : ℝ) - 1) * ((z : ℝ) - 1) :=
                mul_nonneg (by linarith) (by linarith)
              have hmul : ((u : ℝ) - 1) * ((z : ℝ) - 1) * ((z : ℝ) + a) ≤
                  ((u : ℝ) - 1) * ((z : ℝ) - 1) * (2 * z) :=
                mul_le_mul_of_nonneg_left hza hpos
              linarith
            have hterm2 : 0 ≤ ((z : ℝ) - a) * (u : ℝ) *
                ((b : ℝ) * (2 * (z : ℝ) ^ 2 + (u : ℝ) - 1) -
                  ((u : ℝ) - 1) * ((z : ℝ) - 1) * ((z : ℝ) + a)) := by
              have hc : 0 ≤ ((z : ℝ) - a) * (u : ℝ) := mul_nonneg (by linarith) (by linarith)
              exact mul_nonneg hc h2
            linarith
          · push Not at hcase
            set Q : ℝ := 2 * (z : ℝ) ^ 2 + (u : ℝ) - 1
            have hQ : 0 < Q := by dsimp only [Q]; nlinarith
            set bstar : ℝ := 2 * (z : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) / Q
            have hbstar_pos : 0 < bstar := by
              dsimp only [bstar]
              have hnum : 0 < 2 * (z : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) :=
                mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
              exact div_pos hnum hQ
            have hb_lt_bstar : (b : ℝ) < bstar := by
              dsimp only [bstar]
              rw [lt_div_iff₀ hQ]
              exact hcase
            have hbstar_lt : bstar < (u : ℝ) - 1 := by
              dsimp only [bstar]
              rw [div_lt_iff₀ hQ]
              dsimp only [Q]
              have h1 : 2 * (z : ℝ) * ((z : ℝ) - 1) < 2 * (z : ℝ) ^ 2 + (u : ℝ) - 1 := by nlinarith
              have h2 : 0 < (u : ℝ) - 1 := by linarith
              nlinarith
            let L : ℝ → ℝ := fun t =>
              4 * (z : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) *
                (t * (z : ℝ) * ((z : ℝ) - 1) + ((u : ℝ) + z) * ((u : ℝ) + z - 1)) -
              t * (u : ℝ) * Q ^ 2
            have hL0 : 0 < L 0 := by
              dsimp only [L]
              simp only [zero_mul, zero_add, sub_zero]
              have h1 : 0 < 4 * (z : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) :=
                mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
              have h2 : 0 < ((u : ℝ) + z) * ((u : ℝ) + z - 1) :=
                mul_pos (by linarith) (by linarith)
              exact mul_pos h1 h2
            have hLbstar_eq : bstar * (u : ℝ) * L bstar =
                4 * (u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) *
                  ((z : ℝ) ^ 2 * ((z : ℝ) - 1) * ((u : ℝ) - bstar) * ((u : ℝ) - 1 - bstar)) := by
              dsimp only [L, bstar, Q]
              have hQne : 2 * (z : ℝ) ^ 2 + (u : ℝ) - 1 ≠ 0 := ne_of_gt hQ
              field_simp
              ring
            have hLbstar_pos : 0 < L bstar := by
              have hApos : 0 < 4 * (u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) :=
                mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
              have h2 : 0 < (z : ℝ) ^ 2 * ((z : ℝ) - 1) :=
                mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
              have h3 : 0 < (u : ℝ) - bstar := by linarith
              have h4 : 0 < (u : ℝ) - 1 - bstar := by linarith
              have hrhs : 0 < 4 * (u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) *
                  ((z : ℝ) ^ 2 * ((z : ℝ) - 1) * ((u : ℝ) - bstar) * ((u : ℝ) - 1 - bstar)) :=
                mul_pos hApos (mul_pos (mul_pos h2 h3) h4)
              have hbu_pos : 0 < bstar * (u : ℝ) := mul_pos hbstar_pos (by linarith)
              exact pos_of_mul_pos_right (hLbstar_eq ▸ hrhs) hbu_pos.le
            have hLaff : bstar * L (b : ℝ) = (bstar - b) * L 0 + (b : ℝ) * L bstar := by
              dsimp only [L]
              ring
            have hLb_pos : 0 < L (b : ℝ) := by
              have hsum_pos : 0 < (bstar - b) * L 0 + (b : ℝ) * L bstar :=
                add_pos (mul_pos (by linarith) hL0) (mul_pos (by linarith) hLbstar_pos)
              exact pos_of_mul_pos_right (hLaff ▸ hsum_pos) hbstar_pos.le
            have hApos : 0 < 4 * (u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) :=
              mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
            have hD2_id :
                4 * (u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) * D₂ =
                  (2 * (u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) * a - (b : ℝ) * (u : ℝ) * Q) ^ 2 +
                    (b : ℝ) * (u : ℝ) * L (b : ℝ) := by
              dsimp only [D₂, L, Q]
              ring
            have hsq : 0 ≤ (2 * (u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) * a -
                (b : ℝ) * (u : ℝ) * Q) ^ 2 := sq_nonneg _
            have hbuL : 0 < (b : ℝ) * (u : ℝ) * L (b : ℝ) :=
              mul_pos (mul_pos (by linarith) (by linarith)) hLb_pos
            have hmul_pos : 0 ≤ 4 * (u : ℝ) * ((u : ℝ) - 1) * ((z : ℝ) - 1) * D₂ := by
              rw [hD2_id]
              linarith
            exact nonneg_of_mul_nonneg_right hmul_pos hApos

theorem solution (z u : ℕ) (hn : 2 ≤ z + u) :
    (1 ≤ z → 1 ≤ u → ∀ α β : ℝ,
        IsCoreAlloc (unitGame z u) Finset.univ (symAlloc z u α β) ↔
          ∃ ρ ∈ Set.Icc (0 : ℝ) 1,
            α = ρ * alpha1 z u + (1 - ρ) * alpha2 z u ∧
              β = ρ * beta1 z u + (1 - ρ) * beta2 z u) ∧
      (u = 0 → ∀ x : Fin (z + u) → ℝ,
        IsCoreAlloc (unitGame z u) Finset.univ x ↔ x = 0) ∧
      (z = 0 → ∀ β : ℝ,
        IsCoreAlloc (unitGame z u) Finset.univ (fun _ => β) ↔
          β = 1 / 2 + 1 / (2 * ((z + u : ℕ) : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz hu α β
    have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
    have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
    constructor
    · intro h
      have hobs := observation_2 z u hz hu α β h
      have hα_ge : cUnit z u - cUnit (z - 1) u ≤ α := by linarith [hobs.1]
      have hβ_ge : cUnit z u - cUnit z (u - 1) ≤ β := hobs.2
      have hα1_eq : cUnit z u - cUnit (z - 1) u = alpha1 z u := by
        rw [cUnit_eq, cUnit_eq]
        unfold alpha1
        rw [Nat.cast_sub hz, Nat.cast_one]
        have h1 : (z : ℝ) + u ≠ 0 := by linarith
        have h2 : (z : ℝ) - 1 + u ≠ 0 := by linarith
        have h3 : (u : ℝ) + z ≠ 0 := by linarith
        have h4 : (u : ℝ) + z - 1 ≠ 0 := by linarith
        field_simp
        ring
      have hβ2_eq : cUnit z u - cUnit z (u - 1) = beta2 z u := by
        rw [cUnit_eq, cUnit_eq]
        unfold beta2
        rw [Nat.cast_sub hu, Nat.cast_one]
        have h1 : (z : ℝ) + u ≠ 0 := by linarith
        have h2 : (z : ℝ) + ((u : ℝ) - 1) ≠ 0 := by linarith
        have h3 : (u : ℝ) + z ≠ 0 := by linarith
        have h4 : (u : ℝ) + z - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [hα1_eq] at hα_ge
      rw [hβ2_eq] at hβ_ge
      have heff : (z : ℝ) * α + (u : ℝ) * β = cUnit z u := by
        have h1 := h.1
        rw [sum_symAlloc_univ] at h1
        exact h1
      have heff1 := alpha1_beta1_eff z u hz hu
      have heff2 := alpha2_beta2_eff z u hz hu
      have hβ_le : β ≤ beta1 z u := by nlinarith
      have hdiff_pos : 0 < beta1 z u - beta2 z u := by
        unfold beta1 beta2
        have hd : 0 < 2 * ((u : ℝ) + z) * ((u : ℝ) + z - 1) := by nlinarith
        have hnum : 0 < (u : ℝ) + 2 * z - 1 := by linarith
        have heq : (((u : ℝ) + 1) * ((u : ℝ) + 2 * z - 1)) /
              (2 * ((u : ℝ) + z) * ((u : ℝ) + z - 1)) -
            ((u : ℝ) * ((u : ℝ) + 2 * z - 1)) /
              (2 * ((u : ℝ) + z) * ((u : ℝ) + z - 1)) =
            ((u : ℝ) + 2 * z - 1) / (2 * ((u : ℝ) + z) * ((u : ℝ) + z - 1)) := by ring
        rw [heq]
        exact div_pos hnum hd
      set ρ : ℝ := (β - beta2 z u) / (beta1 z u - beta2 z u)
      refine ⟨ρ, ⟨?_, ?_⟩, ?_, ?_⟩
      · exact div_nonneg (by linarith) hdiff_pos.le
      · rw [div_le_one hdiff_pos]
        linarith
      · have hβ_eq : β = ρ * beta1 z u + (1 - ρ) * beta2 z u := by
          dsimp only [ρ]
          have hne : beta1 z u - beta2 z u ≠ 0 := ne_of_gt hdiff_pos
          field_simp
          ring
        have hza : (z : ℝ) * α = (z : ℝ) * (ρ * alpha1 z u + (1 - ρ) * alpha2 z u) := by
          calc (z : ℝ) * α
              = cUnit z u - (u : ℝ) * β := by linarith
            _ = ρ * cUnit z u + (1 - ρ) * cUnit z u -
                  (u : ℝ) * (ρ * beta1 z u + (1 - ρ) * beta2 z u) := by
                rw [hβ_eq]; ring
            _ = ρ * ((z : ℝ) * alpha1 z u + (u : ℝ) * beta1 z u) +
                  (1 - ρ) * ((z : ℝ) * alpha2 z u + (u : ℝ) * beta2 z u) -
                  (u : ℝ) * (ρ * beta1 z u + (1 - ρ) * beta2 z u) := by
                rw [heff1, heff2]
            _ = (z : ℝ) * (ρ * alpha1 z u + (1 - ρ) * alpha2 z u) := by ring
        have hzne : (z : ℝ) ≠ 0 := by linarith
        exact mul_left_cancel₀ hzne hza
      · dsimp only [ρ]
        have hne : beta1 z u - beta2 z u ≠ 0 := ne_of_gt hdiff_pos
        field_simp
        ring
    · rintro ⟨ρ, ⟨hρ0, hρ1⟩, rfl, rfl⟩
      have hc1 : symAlloc z u (alpha1 z u) (beta1 z u) ∈ coreSet (unitGame z u) :=
        alpha1_beta1_core z u hz hu
      have hc2 : symAlloc z u (alpha2 z u) (beta2 z u) ∈ coreSet (unitGame z u) :=
        alpha2_beta2_core z u hz hu
      have hsym : symAlloc z u (ρ * alpha1 z u + (1 - ρ) * alpha2 z u)
            (ρ * beta1 z u + (1 - ρ) * beta2 z u) =
          ρ • symAlloc z u (alpha1 z u) (beta1 z u) +
            (1 - ρ) • symAlloc z u (alpha2 z u) (beta2 z u) := by
        ext k
        simp only [symAlloc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> rfl
      change symAlloc z u _ _ ∈ coreSet (unitGame z u)
      rw [hsym]
      rcases eq_or_lt_of_le hρ0 with rfl | hρ_pos
      · simpa using hc2
      · rcases eq_or_lt_of_le hρ1 with rfl | hρ_lt1
        · simpa using hc1
        · have h1m_pos : 0 < 1 - ρ := by linarith
          have hcp1 := (core_properties (unitGame z u) (unitGame z u)).1 ρ hρ_pos
          have hcp2 := (core_properties (unitGame z u) (unitGame z u)).1 (1 - ρ) h1m_pos
          have hm1 : ρ • symAlloc z u (alpha1 z u) (beta1 z u) ∈ coreSet (ρ • unitGame z u) := by
            rw [hcp1]
            exact Set.smul_mem_smul_set hc1
          have hm2 : (1 - ρ) • symAlloc z u (alpha2 z u) (beta2 z u) ∈
              coreSet ((1 - ρ) • unitGame z u) := by
            rw [hcp2]
            exact Set.smul_mem_smul_set hc2
          have hsum := (core_properties (ρ • unitGame z u) ((1 - ρ) • unitGame z u)).2
            (Set.add_mem_add hm1 hm2)
          have hG : ρ • unitGame z u + (1 - ρ) • unitGame z u = unitGame z u := by
            ext S
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rwa [hG] at hsum
  · intro hu0 x
    subst hu0
    have hzero : ∀ S : Finset (Fin (z + 0)), unitGame z 0 S = 0 := by
      intro S
      rw [unitGame_eq]
      dsimp only
      have hb0 : (S.filter (fun k : Fin (z + 0) => ¬ (k : ℕ) < z)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _
        simp
      simp
    constructor
    · intro hx
      have hle : ∀ i : Fin (z + 0), x i ≤ 0 := by
        intro i
        have hi := hx.2 {i} (Finset.subset_univ _)
        simpa [hzero {i}] using hi
      have hsum : ∑ i : Fin (z + 0), x i = 0 := by
        simpa [hzero Finset.univ] using hx.1
      ext i
      have hneg : ∀ j ∈ (Finset.univ : Finset (Fin (z + 0))), 0 ≤ -x j := fun j _ =>
        neg_nonneg.mpr (hle j)
      have hsum_neg : ∑ j ∈ (Finset.univ : Finset (Fin (z + 0))), (-x j) = 0 := by
        rw [Finset.sum_neg_distrib, hsum, neg_zero]
      have hzero_i := (Finset.sum_eq_zero_iff_of_nonneg hneg).mp hsum_neg i (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      linarith
    · rintro rfl
      refine ⟨?_, ?_⟩
      · simp [hzero Finset.univ]
      · intro T _
        simp [hzero T]
  · intro hz0 β
    subst hz0
    have hu2 : 2 ≤ u := by omega
    have hu_pos : (0 : ℝ) < u := by
      have : (2 : ℝ) ≤ u := by exact_mod_cast hu2
      linarith
    have hunit : ∀ S : Finset (Fin (0 + u)),
        unitGame 0 u S = (S.card : ℝ) * ((S.card : ℝ) + 1) / (2 * (S.card : ℝ)) := by
      intro S
      rw [unitGame_eq]
      dsimp only
      have ha0 : (S.filter (fun k : Fin (0 + u) => (k : ℕ) < 0)).card = 0 := by
        simp
      have hbS : (S.filter (fun k : Fin (0 + u) => ¬ (k : ℕ) < 0)).card = S.card := by
        simp
      rw [ha0, hbS]
      simp
    constructor
    · intro h
      have heff := h.1
      rw [hunit Finset.univ] at heff
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.zero_add,
        nsmul_eq_mul] at heff ⊢
      have hne : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
      have heq : (u : ℝ) * β = (u : ℝ) * (1 / 2 + 1 / (2 * (u : ℝ))) := by
        rw [heff]
        field_simp
      exact mul_left_cancel₀ hne heq
    · intro hβ
      simp only [Nat.zero_add] at hβ
      refine ⟨?_, ?_⟩
      · rw [hunit Finset.univ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.zero_add,
          nsmul_eq_mul, hβ]
        have hne : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
        field_simp
      · intro T _
        rw [hunit T]
        simp only [Finset.sum_const, nsmul_eq_mul, hβ]
        by_cases hT0 : T.card = 0
        · simp [hT0]
        · have hTpos : (0 : ℝ) < T.card := by
            exact_mod_cast Nat.pos_of_ne_zero hT0
          have hTle : (T.card : ℝ) ≤ u := by
            have : T.card ≤ u := by simpa using Finset.card_le_univ T
            exact_mod_cast this
          have hne_u : (u : ℝ) ≠ 0 := ne_of_gt hu_pos
          have hne_T : (T.card : ℝ) ≠ 0 := ne_of_gt hTpos
          rw [← sub_nonneg]
          have heq : (T.card : ℝ) * ((T.card : ℝ) + 1) / (2 * (T.card : ℝ)) -
              (T.card : ℝ) * (1 / 2 + 1 / (2 * (u : ℝ))) =
              ((u : ℝ) - (T.card : ℝ)) / (2 * (u : ℝ)) := by
            field_simp
            ring
          rw [heq]
          exact div_nonneg (by linarith) (by linarith)
