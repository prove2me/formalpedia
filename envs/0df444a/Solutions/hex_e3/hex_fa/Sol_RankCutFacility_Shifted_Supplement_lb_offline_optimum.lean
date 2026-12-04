-- Prove2me | solution 1 for RankCutFacility.Shifted.Supplement.lb_offline_optimum
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-03T17:48:22.435355+00:00
-- url     : https://prove2.me/submissions/e0b4f3fb-5f92-4790-a855-4ffd9c29c5d8

import Definitions.hex_5d.hex_f3.Def_RankCutFacility_Shifted_Supplement_Online

noncomputable section

open RankCutFacility RankCutFacility.Shifted RankCutFacility.Shifted.Supplement
open scoped BigOperators

/-! Unpacking the body of `offlineOpt` for the lower-bound instance: for a nonempty set of
facilities `O`, the total cost is the opening fees plus the per-demand connection costs. -/
def lbCostOf (N : ℕ) (w : Fin N → Fin (lbM N)) (O : Finset (LBFac N)) : ℝ :=
    (∑ y ∈ O, lbUnitFee N y : ℝ) +
    (∑ i : Fin N, sInf ((fun y => lbDist N (Sum.inl (w i)) (Sum.inr y)) '' (O : Set (LBFac N))) : ℝ)

/-- Any demand–facility distance is `1/3` (index in `I`) or `1`, hence ≥ `1/3`. (Plan step 1.) -/
theorem lb_dist_xy (N : ℕ) (i : Fin (lbM N)) (I : LBFac N) :
    lbDist N (Sum.inl i) (Sum.inr I) ≥ 1 / 3 := by
  simp [lbDist]
  split_ifs <;> norm_num

/-- One demand's connection cost to a nonempty facility set `O` is ≥ `1/3`. (Plan step 2;
feeds the two cost lemmas below.) -/
theorem lb_inner_inf (N : ℕ) (w : Fin N → Fin (lbM N)) (O : Finset (LBFac N)) (hO : O.Nonempty)
    (i : Fin N) :
    sInf ((fun y => lbDist N (Sum.inl (w i)) (Sum.inr y)) '' (O : Set (LBFac N))) ≥ 1 / 3 := by
  exact le_csInf (Set.image_nonempty.mpr hO)
    (fun b hb => by rcases hb with ⟨y, _, heq⟩; rw [heq.symm]; simp [lbDist]; split_ifs <;> norm_num)

/-- `Σ_i 1/3 = N/3`. (Arithmetic helper for the two cost lemmas.) -/
theorem sum_one_third (N : ℕ) : (∑ i : Fin N, (1 / 3 : ℝ)) = (N : ℝ) / 3 := by
  simp [one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

namespace P2MHole01_4492635e
/-- If `P ⊆ s` and `P.card ≤ n ≤ s.card`, then there is a finset `I` with
`P ⊆ I ⊆ s` and `I.card = n`. -/
theorem exist_pad {α : Type*} [DecidableEq α] (s : Finset α) (P : Finset α) (n : ℕ)
    (hP : P ⊆ s) (hpc : P.card ≤ n) (hns : n ≤ s.card) :
    ∃ I : Finset α, P ⊆ I ∧ I ⊆ s ∧ I.card = n := by
  classical
  have hinter : P ∩ s = P := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨hxP, _⟩
      exact hxP
    · intro hxP
      exact ⟨hxP, hP hxP⟩
  have hcard : (s \ P).card = s.card - P.card := by
    rw [Finset.card_sdiff, hinter]
  have hroom : n - P.card ≤ (s \ P).card := by
    rw [hcard]
    exact Nat.sub_le_sub_right hns P.card
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.le_card_iff_exists_subset_card.mp hroom
  have hdisj : Disjoint (P : Finset α) Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    exact (Finset.mem_sdiff.mp (hQsub hxQ)).2 hxP
  refine ⟨P ∪ Q, Finset.subset_union_left, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hpx | hqx
    · exact hP hpx
    · exact (Finset.mem_sdiff.mp (hQsub hqx)).1
  · rw [Finset.card_union_of_disjoint hdisj, hQcard]
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel hpc

theorem solution (N : ℕ) (hN : (2 : ℕ) ≤ N) (w : Fin N → Fin (lbM N)) :
  ∃ (I : Finset (Fin (lbM N))), I.card = N ∧ ∀ (i : Fin N), w i ∈ I := by
  have hmn : N ≤ lbM N := by
    rw [lbM]
    have hA : N ≤ 2 * N := by
      calc
        N = N * 1 := (Nat.mul_one N).symm
        _ ≤ N * 2 := Nat.mul_le_mul_left N (by norm_num : 1 ≤ 2)
        _ = 2 * N := Nat.mul_comm N 2
    have hN1 : 1 ≤ N - 1 := Nat.sub_le_sub_right hN 1
    have hB : 2 * N ≤ 2 * N * (N - 1) := by
      calc
        2 * N = (2 * N) * 1 := (Nat.mul_one (2 * N)).symm
        _ ≤ (2 * N) * (N - 1) := Nat.mul_le_mul_left (2 * N) hN1
    exact Nat.le_trans hA hB
  have hcardU : (Finset.univ : Finset (Fin (lbM N))).card = lbM N := by
    simp [Finset.card_univ, Fintype.card_fin]
  set s := (Finset.univ : Finset (Fin (lbM N))) with hs
  set P := (Finset.univ : Finset (Fin N)).image (fun i => w i) with hP
  have hPsub : P ⊆ s := by
    intro x hx
    rw [hP, Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact Finset.mem_univ (w i)
  have hPmem : ∀ i : Fin N, w i ∈ P := by
    intro i
    exact Finset.mem_image_of_mem (fun i => w i) (Finset.mem_univ i)
  have hPcard : P.card ≤ N := by
    rw [hP]
    refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_fin]
  obtain ⟨I, hIsub, hIin, hIcard⟩ := exist_pad s P N hPsub hPcard (by rw [hcardU]; exact hmn)
  exact ⟨I, hIcard, fun i => hIsub (hPmem i)⟩
end P2MHole01_4492635e

-- riskiest
/-- There is an `N`-element index set `I` containing every drawn demand index `w i`.
(Plan step 4; `lbM N = 2N(N−1) ≥ N` for `N ≥ 2`, so the distinct drawn indices can be padded.) -/
theorem lb_exists_I (N : ℕ) (hN : 2 ≤ N) (w : Fin N → Fin (lbM N)) :
    ∃ (I : Finset (Fin (lbM N))), I.card = N ∧ ∀ i, w i ∈ I := by
  (first | exact P2MHole01_4492635e.solution N hN w | (apply P2MHole01_4492635e.solution <;> assumption))

/-- The total cost of the singleton `{y_I}` with `I ⊇ range w` and `|I| = N` is exactly `1 + N/3`:
one facility's fee plus `N` connections of `1/3`. (Plan steps 5+6.) -/
theorem lb_single_cost (N : ℕ) (hN : 2 ≤ N) (w : Fin N → Fin (lbM N)) (I : Finset (Fin (lbM N)))
    (hIcard : I.card = N) (hIall : ∀ i, w i ∈ I) :
    lbCostOf N w (Finset.cons ⟨I, hIcard⟩ ∅ (Finset.notMem_empty _) : Finset (LBFac N)) =
      1 + (N : ℝ) / 3 := by
  have hO : (Finset.cons ⟨I, hIcard⟩ ∅ (Finset.notMem_empty _) : Finset (LBFac N)) = {⟨I, hIcard⟩} := by
    rw [Finset.cons_empty]
  rw [hO]
  have hd : ∀ i : Fin N, lbDist N (Sum.inl (w i)) (Sum.inr ⟨I, hIcard⟩) = 1 / 3 := by
    intro i
    simp [lbDist, hIall]
  simp [lbCostOf, lbUnitFee, hd]
  ring

namespace P2MHole03_a7b67d8c
theorem solution (N : ℕ) (hN : (2 : ℕ) ≤ N) (w : Fin N → Fin (lbM N)) (O : Finset (LBFac N))
  (hO : O.Nonempty) : (1 : ℝ) + ↑N / (3 : ℝ) ≤ lbCostOf N w O := by
  have hOpen : (∑ y ∈ O, lbUnitFee N y : ℝ) ≥ 1 := by
    have hopen_eq : (∑ y ∈ O, lbUnitFee N y : ℝ) = (O.card : ℝ) := by
      simp [lbUnitFee, Finset.sum_const, nsmul_eq_mul]
    rw [hopen_eq, ← Nat.cast_one]
    exact (Nat.cast_le (α := ℝ) (m := (1 : ℕ)) (n := O.card)).mpr (Nat.succ_le_iff.mpr (Finset.card_pos.mpr hO))
  have hConn : (∑ i : Fin N, sInf ((fun y => lbDist N (Sum.inl (w i)) (Sum.inr y)) '' (O : Set (LBFac N))) : ℝ)
      ≥ (N : ℝ) / 3 := by
    have hpoint : (∑ i : Fin N, sInf ((fun y => lbDist N (Sum.inl (w i)) (Sum.inr y)) '' (O : Set (LBFac N))) : ℝ)
        ≥ ∑ i : Fin N, (1 / 3 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact lb_inner_inf N w O hO i
    rw [sum_one_third] at hpoint
    exact hpoint
  rw [lbCostOf]
  exact add_le_add hOpen hConn
end P2MHole03_a7b67d8c

/-- Every nonempty facility set `O` costs at least `1 + N/3`: fees ≥ 1 plus connection ≥ N/3.
(Plan step 3.) -/
theorem lb_total_cost (N : ℕ) (hN : 2 ≤ N) (w : Fin N → Fin (lbM N)) (O : Finset (LBFac N))
    (hO : O.Nonempty) :
    1 + (N : ℝ) / 3 ≤ lbCostOf N w O := by
  (first | exact P2MHole03_a7b67d8c.solution N hN w O hO | (apply P2MHole03_a7b67d8c.solution <;> assumption))

/-! Lemma 6.3 (PDF p. 21, printed p. 19): for every realization `x_{w_1}, …, x_{w_N}` of the
demand points, `OPT = 1 + N/3` in the unit-cost prescribed-candidate instance. -/
theorem solution (N : ℕ) (hN : 2 ≤ N) (w : Fin N → Fin (lbM N)) :
    offlineOpt (lbDist N) (lbSite N) (lbUnitFee N) (fun i => (Sum.inl (w i) : LBPoint N)) =
      1 + (N : ℝ) / 3 := by
  let S : Set ℝ := {v | ∃ O : Finset (LBFac N), O.Nonempty ∧ v = lbCostOf N w O}
  rw [show offlineOpt (lbDist N) (lbSite N) (lbUnitFee N) (fun i => (Sum.inl (w i) : LBPoint N)) =
      sInf S from rfl]
  obtain ⟨I, hIcard, hIall⟩ := lb_exists_I N hN w
  have hmem : (1 + (N : ℝ) / 3) ∈ S :=
    ⟨(Finset.cons ⟨I, hIcard⟩ ∅ (Finset.notMem_empty _) : Finset (LBFac N)),
      ⟨⟨⟨I, hIcard⟩, Finset.mem_singleton.mpr rfl⟩,
        (lb_single_cost N hN w I hIcard hIall).symm⟩⟩
  have hmin : ∀ v ∈ S, 1 + (N : ℝ) / 3 ≤ v := by
    rintro v ⟨O, hO, rfl⟩
    exact lb_total_cost N hN w O hO
  apply le_antisymm
  · exact csInf_le ⟨1 + (N : ℝ) / 3, hmin⟩ hmem
  · exact le_csInf ⟨1 + (N : ℝ) / 3, hmem⟩ hmin
