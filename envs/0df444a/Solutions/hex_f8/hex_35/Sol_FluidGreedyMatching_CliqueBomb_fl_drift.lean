-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_drift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:58.424165+00:00
-- url     : https://prove2.me/submissions/2f558df8-0005-44d5-9096-d5e3611530b1

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology
open FluidGreedyMatching.CliqueBomb
set_option linter.unusedSimpArgs false

namespace FLHelp_drift

theorem pexp_uniform {α : Type} [Fintype α] (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    pexp (PMF.uniformOfFinset s hs) f = (s.card : ℝ)⁻¹ * ∑ x ∈ s, f x := by
  classical
  unfold pexp
  simp only [PMF.uniformOfFinset_apply]
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_congr rfl (fun x hx => ?_)
    simp [hx, ENNReal.toReal_inv]
  · intro x _ hx
    simp [hx]

theorem pexp_step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : RunState V) (hU : S.1.Nonempty) (f : RunState V → ℝ) :
    pexp (stepLaw G none S) f = (S.1.card : ℝ)⁻¹ * ∑ v ∈ S.1,
      (if (activeNeighbors G S.1 v).Nonempty then
        ((activeNeighbors G S.1 v).card : ℝ)⁻¹ *
          ∑ w ∈ activeNeighbors G S.1 v, f ((S.1.erase v).erase w, insert s(v, w) S.2)
      else f (S.1.erase v, S.2)) := by
  unfold stepLaw
  rw [dif_pos hU, pexp_bind, pexp_uniform]
  congr 1
  refine Finset.sum_congr rfl (fun v _ => ?_)
  dsimp only
  split_ifs with hN
  · rw [pexp_map, pexp_uniform]
  · rw [pexp_pure]

variable {n m : ℕ}

theorem hub_eq (U : Finset (BombVertex n m)) (c : Fin 4) :
    (hubClassCount U c : ℝ) = ∑ i : Fin n, if (Sum.inl (c, i) : BombVertex n m) ∈ U then 1 else 0 := by
  unfold hubClassCount
  rw [Finset.card_filter]; push_cast; rfl

theorem pair_eq (U : Finset (BombVertex n m)) (p q : Bool) :
    (pairCount U p q : ℝ) = ∑ j : Fin m,
      if (((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U ↔ p = true) ∧
        ((Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U ↔ q = true)) then 1 else 0 := by
  unfold pairCount
  rw [Finset.card_filter]; push_cast; rfl

theorem sum_change {ι : Type} [Fintype ι] [DecidableEq ι] (f g : ι → ℝ) (j0 : ι)
    (h : ∀ j, j ≠ j0 → g j = f j) : ∑ j, g j = ∑ j, f j - f j0 + g j0 := by
  rw [Fintype.sum_eq_add_sum_compl j0 g, Fintype.sum_eq_add_sum_compl j0 f]
  have : ∑ i ∈ ({j0}ᶜ : Finset ι), g i = ∑ i ∈ ({j0}ᶜ : Finset ι), f i :=
    Finset.sum_congr rfl (fun j hj => h j (by simpa using hj))
  rw [this]; ring


theorem hub_erase_inl (U : Finset (BombVertex n m)) (c d : Fin 4) (i : Fin n) :
    (hubClassCount (U.erase (Sum.inl (d, i))) c : ℝ) =
      hubClassCount U c - (if d = c ∧ (Sum.inl (d, i) : BombVertex n m) ∈ U then 1 else 0) := by
  rw [hub_eq, hub_eq U c,
    sum_change (fun j => if (Sum.inl (c, j) : BombVertex n m) ∈ U then (1:ℝ) else 0) _ i]
  · by_cases hdc : d = c
    · subst hdc; by_cases h : (Sum.inl (d, i) : BombVertex n m) ∈ U <;> simp [h]
    · have : (Sum.inl (c, i) : BombVertex n m) ≠ Sum.inl (d, i) := by
        intro h; apply hdc; simp at h; exact h.symm
      simp [hdc, Finset.mem_erase, this]
  · intro j hj
    have : (Sum.inl (c, j) : BombVertex n m) ≠ Sum.inl (d, i) := by
      intro h; apply hj; simp at h; exact h.2
    simp [Finset.mem_erase, this]

theorem hub_erase_inr (U : Finset (BombVertex n m)) (c : Fin 4) (x : Fin 2 × Fin m) :
    (hubClassCount (U.erase (Sum.inr x)) c : ℝ) = hubClassCount U c := by
  rw [hub_eq, hub_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Finset.mem_erase]

theorem pair_erase_inl (U : Finset (BombVertex n m)) (p q : Bool) (x : Fin 4 × Fin n) :
    (pairCount (U.erase (Sum.inl x)) p q : ℝ) = pairCount U p q := by
  rw [pair_eq, pair_eq]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [Finset.mem_erase]

theorem pair_erase_inr (U : Finset (BombVertex n m)) (p q : Bool) (d : Fin 2) (j : Fin m) :
    (pairCount (U.erase (Sum.inr (d, j))) p q : ℝ) = pairCount U p q
      - (if (((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U ↔ p = true) ∧
        ((Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U ↔ q = true)) then 1 else 0)
      + (if (((Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U.erase (Sum.inr (d, j)) ↔ p = true) ∧
        ((Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U.erase (Sum.inr (d, j)) ↔ q = true))
        then 1 else 0) := by
  rw [pair_eq, pair_eq, sum_change _ _ j]
  intro j' hj
  have h0 : (Sum.inr ((0 : Fin 2), j') : BombVertex n m) ≠ Sum.inr (d, j) := by
    intro h; apply hj; simp at h; exact h.2
  have h1 : (Sum.inr ((1 : Fin 2), j') : BombVertex n m) ≠ Sum.inr (d, j) := by
    intro h; apply hj; simp at h; exact h.2
  simp [Finset.mem_erase, h0, h1]

def ev (k : Fin 8) : Vec 8 := Pi.single k 1

def selfDel (U : Finset (BombVertex n m)) : BombVertex n m → Vec 8
  | Sum.inl (c, i) => if (Sum.inl (c, i) : BombVertex n m) ∈ U then ev ⟨c.val, by omega⟩ else 0
  | Sum.inr (d, j) => if (Sum.inr (d, j) : BombVertex n m) ∈ U then
      (if d = 0 then (if (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U then ev 4 - ev 6 else ev 5)
       else (if (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U then ev 4 - ev 5 else ev 6))
    else 0

theorem counts_erase (U : Finset (BombVertex n m)) (M : Finset (Sym2 (BombVertex n m)))
    (x : BombVertex n m) :
    bombCounts (U.erase x, M) = bombCounts (U, M) - selfDel U x := by
  funext k
  rcases x with ⟨c, i⟩ | ⟨d, j⟩
  · fin_cases c <;> fin_cases k <;>
      simp [bombCounts, selfDel, ev, hub_erase_inl, pair_erase_inl] <;>
      split_ifs <;> simp_all
  · fin_cases d <;> fin_cases k <;>
      simp [bombCounts, selfDel, ev, hub_erase_inr, pair_erase_inr,
        Finset.mem_erase] <;>
      by_cases h0 : (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U <;>
      by_cases h1 : (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U <;> simp [h0, h1]


theorem sum_univ_bomb {E : Type} [AddCommMonoid E] (g : BombVertex n m → E) :
    ∑ v, g v = ∑ i, g (Sum.inl (0, i)) + ∑ i, g (Sum.inl (1, i)) + ∑ i, g (Sum.inl (2, i)) +
      ∑ i, g (Sum.inl (3, i)) + ∑ j, g (Sum.inr (0, j)) + ∑ j, g (Sum.inr (1, j)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fin.sum_univ_two]
  simp only [add_assoc]

variable (σ : ℝ) (κ : Bool) (n)

theorem nbr_sum {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (v : BombVertex n (satellites σ n)) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U v, F w =
      ∑ w, (by classical exact if w ∈ U ∧ (doubleBomb σ κ n).Adj v w then F w else 0) := by
  classical
  unfold activeNeighbors
  rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ U)]
  · refine Finset.sum_congr rfl (fun w hw => ?_)
    simp [hw]
  · intro w _ hw; simp [hw]

theorem nbr_Xhub {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (i : Fin n) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i)), F w =
      (∑ i', if (Sum.inl (0, i') ∈ U ∧ κ = true ∧ i' ≠ i) then F (Sum.inl (0, i')) else 0) + (∑ i', if Sum.inl (1, i') ∈ U then F (Sum.inl (1, i')) else 0) + (if Sum.inl (2, i) ∈ U then F (Sum.inl (2, i)) else 0) + (∑ j', if Sum.inr (0, j') ∈ U then F (Sum.inr (0, j')) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = ∑ i', if (Sum.inl (0, i') ∈ U ∧ κ = true ∧ i' ≠ i) then F (Sum.inl (0, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U <;>
      by_cases hk : κ = true <;> rcases eq_or_ne i' i with hi | hi
    all_goals first
      | (subst hi; simp [h, hk, doubleBomb, bombEdge])
      | simp [h, hk, hi, hi.symm, doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = ∑ i', if Sum.inl (1, i') ∈ U then F (Sum.inl (1, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = if Sum.inl (2, i) ∈ U then F (Sum.inl (2, i)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [doubleBomb, bombEdge]
    · intro i' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = ∑ j', if Sum.inr (0, j') ∈ U then F (Sum.inr (0, j')) else 0 := by
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    by_cases h : (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (0, i)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]

theorem nbr_Yhub {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (i : Fin n) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i)), F w =
      (∑ i', if Sum.inl (0, i') ∈ U then F (Sum.inl (0, i')) else 0) + (∑ i', if (Sum.inl (1, i') ∈ U ∧ κ = true ∧ i' ≠ i) then F (Sum.inl (1, i')) else 0) + (if Sum.inl (3, i) ∈ U then F (Sum.inl (3, i)) else 0) + (∑ j', if Sum.inr (1, j') ∈ U then F (Sum.inr (1, j')) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = ∑ i', if Sum.inl (0, i') ∈ U then F (Sum.inl (0, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = ∑ i', if (Sum.inl (1, i') ∈ U ∧ κ = true ∧ i' ≠ i) then F (Sum.inl (1, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U <;>
      by_cases hk : κ = true <;> rcases eq_or_ne i' i with hi | hi
    all_goals first
      | (subst hi; simp [h, hk, doubleBomb, bombEdge])
      | simp [h, hk, hi, hi.symm, doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = if Sum.inl (3, i) ∈ U then F (Sum.inl (3, i)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [doubleBomb, bombEdge]
    · intro i' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (1, i)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = ∑ j', if Sum.inr (1, j') ∈ U then F (Sum.inr (1, j')) else 0 := by
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    by_cases h : (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]

theorem nbr_Xant {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (i : Fin n) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i)), F w =
      (if Sum.inl (0, i) ∈ U then F (Sum.inl (0, i)) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = if Sum.inl (0, i) ∈ U then F (Sum.inl (0, i)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [doubleBomb, bombEdge]
    · intro i' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (2, i)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]

theorem nbr_Yant {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (i : Fin n) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i)), F w =
      (if Sum.inl (1, i) ∈ U then F (Sum.inl (1, i)) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = if Sum.inl (1, i) ∈ U then F (Sum.inl (1, i)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [doubleBomb, bombEdge]
    · intro i' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inl (3, i)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]

theorem nbr_P {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (j : Fin (satellites σ n)) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j)), F w =
      (∑ i', if Sum.inl (0, i') ∈ U then F (Sum.inl (0, i')) else 0) + (if Sum.inr (1, j) ∈ U then F (Sum.inr (1, j)) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = ∑ i', if Sum.inl (0, i') ∈ U then F (Sum.inl (0, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (0, j)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = if Sum.inr (1, j) ∈ U then F (Sum.inr (1, j)) else 0 := by
    rw [Finset.sum_eq_single j]
    · simp [doubleBomb, bombEdge]
    · intro j' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]

theorem nbr_Q {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (j : Fin (satellites σ n)) (F : BombVertex n (satellites σ n) → E) :
    ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j)), F w =
      (∑ i', if Sum.inl (1, i') ∈ U then F (Sum.inl (1, i')) else 0) + (if Sum.inr (0, j) ∈ U then F (Sum.inr (0, j)) else 0) := by
  classical
  rw [nbr_sum, sum_univ_bomb]
  have hinl0 : (∑ i' : Fin n, (if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inl (0, i')) then F (Sum.inl (0, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl1 : (∑ i' : Fin n, (if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inl (1, i')) then F (Sum.inl (1, i')) else 0)) = ∑ i', if Sum.inl (1, i') ∈ U then F (Sum.inl (1, i')) else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    by_cases h : (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U <;> simp [h, doubleBomb, bombEdge]
  have hinl2 : (∑ i' : Fin n, (if (Sum.inl (2, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inl (2, i')) then F (Sum.inl (2, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinl3 : (∑ i' : Fin n, (if (Sum.inl (3, i') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inl (3, i')) then F (Sum.inl (3, i')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun i' _ => ?_); simp [doubleBomb, bombEdge]
  have hinr0 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (0, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inr (0, j')) then F (Sum.inr (0, j')) else 0)) = if Sum.inr (0, j) ∈ U then F (Sum.inr (0, j)) else 0 := by
    rw [Finset.sum_eq_single j]
    · simp [doubleBomb, bombEdge]
    · intro j' _ hi; simp [doubleBomb, bombEdge, Ne.symm hi, hi]
    · simp
  have hinr1 : (∑ j' : Fin (satellites σ n), (if (Sum.inr (1, j') : BombVertex n (satellites σ n)) ∈ U ∧ (doubleBomb σ κ n).Adj (Sum.inr (1, j)) (Sum.inr (1, j')) then F (Sum.inr (1, j')) else 0)) = 0 := by
    refine Finset.sum_eq_zero (fun j' _ => ?_); simp [doubleBomb, bombEdge]
  rw [hinl0, hinl1, hinl2, hinl3, hinr0, hinr1]; simp only [add_zero, zero_add]



section Lcount
variable {n} {E : Type} [AddCommGroup E] [Module ℝ E]

theorem L1 (U : Finset (BombVertex n m)) (c : Fin 4) (A : E) :
    (∑ i, if (Sum.inl (c, i) : BombVertex n m) ∈ U then A else 0) = (hubClassCount U c : ℝ) • A := by
  rw [hub_eq, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

theorem L1k (U : Finset (BombVertex n m)) (c : Fin 4) (i : Fin n)
    (hc : (Sum.inl (c, i) : BombVertex n m) ∈ U) (A : E) :
    (∑ i', if ((Sum.inl (c, i') : BombVertex n m) ∈ U ∧ κ = true ∧ i' ≠ i) then A else 0) =
      ((if κ then 1 else 0) * ((hubClassCount U c : ℝ) - 1)) • A := by
  cases κ
  · simp
  · simp only [if_true, one_mul, true_and]
    rw [sub_smul, one_smul, ← L1 U c A]
    have := Fintype.sum_eq_add_sum_compl i
      (fun i' => if (Sum.inl (c, i') : BombVertex n m) ∈ U then A else 0)
    have h2 := Fintype.sum_eq_add_sum_compl i
      (fun i' => if ((Sum.inl (c, i') : BombVertex n m) ∈ U ∧ i' ≠ i) then A else 0)
    rw [this, h2]
    simp only [hc, if_true, ne_eq, not_true_eq_false, and_false, if_false, zero_add]
    have h3 : ∑ x ∈ ({i}ᶜ : Finset (Fin n)),
        (if ((Sum.inl (c, x) : BombVertex n m) ∈ U ∧ ¬x = i) then A else 0) =
        ∑ x ∈ ({i}ᶜ : Finset (Fin n)), (if (Sum.inl (c, x) : BombVertex n m) ∈ U then A else 0) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have : ¬ x = i := by simpa using hx
      simp [this]
    rw [h3]; abel

theorem L2 (U : Finset (BombVertex n m)) (ch ca : Fin 4)
    (hinv : ∀ i, (Sum.inl (ch, i) : BombVertex n m) ∈ U → (Sum.inl (ca, i) : BombVertex n m) ∈ U)
    (A B : E) :
    (∑ i, if (Sum.inl (ca, i) : BombVertex n m) ∈ U then
        (if (Sum.inl (ch, i) : BombVertex n m) ∈ U then A else B) else 0) =
      (hubClassCount U ch : ℝ) • A + ((hubClassCount U ca : ℝ) - hubClassCount U ch) • B := by
  rw [hub_eq, hub_eq, Finset.sum_smul, sub_smul, Finset.sum_smul, Finset.sum_smul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h1 : (Sum.inl (ch, i) : BombVertex n m) ∈ U
  · simp [h1, hinv i h1]
  · by_cases h2 : (Sum.inl (ca, i) : BombVertex n m) ∈ U <;> simp [h1, h2]

theorem L3 (U : Finset (BombVertex n m)) (A B : E) :
    (∑ j, if (Sum.inr (0, j) : BombVertex n m) ∈ U then
        (if (Sum.inr (1, j) : BombVertex n m) ∈ U then A else B) else 0) =
      (pairCount U true true : ℝ) • A + (pairCount U true false : ℝ) • B := by
  rw [pair_eq, pair_eq, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U <;>
    by_cases h2 : (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U <;> simp [h1, h2]

theorem L3' (U : Finset (BombVertex n m)) (A B : E) :
    (∑ j, if (Sum.inr (1, j) : BombVertex n m) ∈ U then
        (if (Sum.inr (0, j) : BombVertex n m) ∈ U then A else B) else 0) =
      (pairCount U true true : ℝ) • A + (pairCount U false true : ℝ) • B := by
  rw [pair_eq, pair_eq, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : (Sum.inr ((0 : Fin 2), j) : BombVertex n m) ∈ U <;>
    by_cases h2 : (Sum.inr ((1 : Fin 2), j) : BombVertex n m) ∈ U <;> simp [h1, h2]

theorem counts_insert (U : Finset (BombVertex n m)) (M : Finset (Sym2 (BombVertex n m)))
    (e : Sym2 (BombVertex n m)) (he : e ∉ M) :
    bombCounts (U, insert e M) = bombCounts (U, M) + ev 7 := by
  funext k
  fin_cases k <;> simp [bombCounts, ev, Finset.card_insert_of_notMem he]

end Lcount

noncomputable def afterVec (S : RunState (BombVertex n (satellites σ n))) (v : BombVertex n (satellites σ n)) :
    Vec 8 :=
  if (activeNeighbors (doubleBomb σ κ n) S.1 v).Nonempty then
    ((activeNeighbors (doubleBomb σ κ n) S.1 v).card : ℝ)⁻¹ •
      ∑ w ∈ activeNeighbors (doubleBomb σ κ n) S.1 v,
        bombCounts ((S.1.erase v).erase w, insert s(v, w) S.2)
  else bombCounts (S.1.erase v, S.2)

theorem pexp_counts (S : RunState (BombVertex n (satellites σ n))) (hU : S.1.Nonempty)
    (i : Fin 8) :
    pexp (stepLaw (doubleBomb σ κ n) none S) (fun S' => bombCounts S' i) =
      ((S.1.card : ℝ)⁻¹ • ∑ v ∈ S.1, afterVec n σ κ S v) i := by
  rw [pexp_step _ _ hU]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun v _ => ?_)
  unfold afterVec
  split_ifs <;> simp [Finset.sum_apply]

theorem after_nonempty (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n))))
    (hM : ∀ e ∈ M, ∀ x ∈ e, x ∉ U) (v : BombVertex n (satellites σ n)) (hv : v ∈ U)
    (hN : (activeNeighbors (doubleBomb σ κ n) U v).Nonempty) :
    afterVec n σ κ (U, M) v = bombCounts (U, M) - selfDel U v + ev 7 -
      ((activeNeighbors (doubleBomb σ κ n) U v).card : ℝ)⁻¹ •
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U v, selfDel (U.erase v) w := by
  unfold afterVec
  rw [if_pos hN]
  dsimp only
  have hc : ((activeNeighbors (doubleBomb σ κ n) U v).card : ℝ) ≠ 0 := by
    have := hN.card_pos; positivity
  have : ∀ w ∈ activeNeighbors (doubleBomb σ κ n) U v,
      bombCounts ((U.erase v).erase w, insert s(v, w) M) =
        (bombCounts (U, M) - selfDel U v + ev 7) - selfDel (U.erase v) w := by
    intro w _
    have he : s(v, w) ∉ M := fun h => hM _ h v (Sym2.mem_mk_left v w) hv
    rw [counts_insert _ _ _ he, counts_erase, counts_erase]; abel
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem after_empty (S : RunState (BombVertex n (satellites σ n))) (v : BombVertex n (satellites σ n))
    (hN : ¬ (activeNeighbors (doubleBomb σ κ n) S.1 v).Nonempty) :
    afterVec n σ κ S v = bombCounts (S.1.erase v, S.2) := by
  unfold afterVec; rw [if_neg hN]

section Lsat
variable {n} {E : Type} [AddCommGroup E] [Module ℝ E]
theorem L3s (U : Finset (BombVertex n m)) (A : E) :
    (∑ j, if (Sum.inr (0, j) : BombVertex n m) ∈ U then A else 0) =
      ((pairCount U true true : ℝ) + pairCount U true false) • A := by
  have := L3 U A A; simp only [ite_self] at this; rw [this, add_smul]
theorem L3s' (U : Finset (BombVertex n m)) (A : E) :
    (∑ j, if (Sum.inr (1, j) : BombVertex n m) ∈ U then A else 0) =
      ((pairCount U true true : ℝ) + pairCount U false true) • A := by
  have := L3' U A A; simp only [ite_self] at this; rw [this, add_smul]
end Lsat

theorem D_Xhub (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (i : Fin n)
    (hv : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inl (0, i)) - bombCounts (U, M) =
      ev 7 - ev 0 - ((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1) + hubClassCount U 1 + 1 +
        ((pairCount U true true : ℝ) + pairCount U true false))⁻¹ •
        (((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1)) • ev 0 +
          (hubClassCount U 1 : ℝ) • ev 1 + ev 2 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 6) + (pairCount U true false : ℝ) • ev 5)) := by
  have ha : (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U := hS.1 i hv
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i))).Nonempty := by
    refine ⟨Sum.inl (2, i), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨ha, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i))).card : ℝ) =
      (if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1) + hubClassCount U 1 + 1 +
        ((pairCount U true true : ℝ) + pairCount U true false) := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (0, i)), (1 : ℝ) := by simp
    rw [h1, nbr_Xhub n σ κ U i (fun _ => (1 : ℝ)), L1k κ U 0 i hv, L1, if_pos ha, L3s]
    simp
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard]
  rw [nbr_Xhub n σ κ U i (selfDel (U.erase (Sum.inl (0, i))))]
  have p1 : (∑ i' : Fin n, if ((Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ κ = true ∧ i' ≠ i)
      then selfDel (U.erase (Sum.inl (0, i))) (Sum.inl (0, i')) else 0) =
      ∑ i' : Fin n, if ((Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U ∧ κ = true ∧ i' ≠ i)
      then ev 0 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h.1, h.2.2]
    · rfl
  have p2 : (∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (0, i))) (Sum.inl (1, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U then ev 1 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have p3 : (if (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (0, i))) (Sum.inl (2, i)) else 0) = ev 2 := by
    simp [selfDel, Finset.mem_erase, ha]
  have p4 : (∑ j : Fin (satellites σ n), if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (0, i))) (Sum.inr (0, j)) else 0) =
      ∑ j : Fin (satellites σ n), if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U
      then (if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U then ev 4 - ev 6 else ev 5)
      else 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h h' <;> simp_all [selfDel, Finset.mem_erase]
  rw [p1, p2, p3, p4, L1k κ U 0 i hv, L1, L3]
  have : selfDel U (Sum.inl (0, i)) = ev 0 := by simp [selfDel, hv]
  rw [this]; abel

theorem D_Yhub (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (i : Fin n)
    (hv : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inl (1, i)) - bombCounts (U, M) =
      ev 7 - ev 1 - ((hubClassCount U 0 : ℝ) + (if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1) + 1 +
        ((pairCount U true true : ℝ) + pairCount U false true))⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 +
          ((if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1)) • ev 1 + ev 3 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 5) + (pairCount U false true : ℝ) • ev 6)) := by
  have ha : (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U := hS.2.1 i hv
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i))).Nonempty := by
    refine ⟨Sum.inl (3, i), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨ha, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i))).card : ℝ) =
      (hubClassCount U 0 : ℝ) + (if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1) + 1 +
        ((pairCount U true true : ℝ) + pairCount U false true) := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (1, i)), (1 : ℝ) := by simp
    rw [h1, nbr_Yhub n σ κ U i (fun _ => (1 : ℝ)), L1k κ U 1 i hv, L1, if_pos ha, L3s']
    simp
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard]
  rw [nbr_Yhub n σ κ U i (selfDel (U.erase (Sum.inl (1, i))))]
  have p1 : (∑ i' : Fin n, if ((Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ κ = true ∧ i' ≠ i)
      then selfDel (U.erase (Sum.inl (1, i))) (Sum.inl (1, i')) else 0) =
      ∑ i' : Fin n, if ((Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U ∧ κ = true ∧ i' ≠ i)
      then ev 1 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h.1, h.2.2]
    · rfl
  have p2 : (∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (1, i))) (Sum.inl (0, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U then ev 0 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have p3 : (if (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (1, i))) (Sum.inl (3, i)) else 0) = ev 3 := by
    simp [selfDel, Finset.mem_erase, ha]
  have p4 : (∑ j : Fin (satellites σ n), if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inl (1, i))) (Sum.inr (1, j)) else 0) =
      ∑ j : Fin (satellites σ n), if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U
      then (if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U then ev 4 - ev 5 else ev 6)
      else 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs with h h' <;> simp_all [selfDel, Finset.mem_erase]
  rw [p1, p2, p3, p4, L1k κ U 1 i hv, L1, L3']
  have : selfDel U (Sum.inl (1, i)) = ev 1 := by simp [selfDel, hv]
  rw [this]; abel

theorem D_Xatt (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (i : Fin n)
    (hv : (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U)
    (hh : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inl (2, i)) - bombCounts (U, M) = ev 7 - ev 2 - ev 0 := by
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).Nonempty := by
    refine ⟨Sum.inl (0, i), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨hh, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).card : ℝ) = 1 := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i)), (1 : ℝ) := by simp
    rw [h1, nbr_Xant n σ κ U i (fun _ => (1 : ℝ)), if_pos hh]
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_Xant n σ κ U i (selfDel (U.erase (Sum.inl (2, i)))), if_pos hh]
  have h1 : selfDel (U.erase (Sum.inl (2, i))) (Sum.inl (0, i)) = ev 0 := by
    simp [selfDel, Finset.mem_erase, hh]
  have h2 : selfDel U (Sum.inl (2, i)) = ev 2 := by simp [selfDel, hv]
  rw [h1, h2, inv_one, one_smul]; abel

theorem D_Yatt (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (i : Fin n)
    (hv : (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U)
    (hh : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inl (3, i)) - bombCounts (U, M) = ev 7 - ev 3 - ev 1 := by
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).Nonempty := by
    refine ⟨Sum.inl (1, i), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨hh, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).card : ℝ) = 1 := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i)), (1 : ℝ) := by simp
    rw [h1, nbr_Yant n σ κ U i (fun _ => (1 : ℝ)), if_pos hh]
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_Yant n σ κ U i (selfDel (U.erase (Sum.inl (3, i)))), if_pos hh]
  have h1 : selfDel (U.erase (Sum.inl (3, i))) (Sum.inl (1, i)) = ev 1 := by
    simp [selfDel, Finset.mem_erase, hh]
  have h2 : selfDel U (Sum.inl (3, i)) = ev 3 := by simp [selfDel, hv]
  rw [h1, h2, inv_one, one_smul]; abel

theorem D_Xiso (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (i : Fin n)
    (hv : (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U)
    (hh : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∉ U) :
    afterVec n σ κ (U, M) (Sum.inl (2, i)) - bombCounts (U, M) = -ev 2 := by
  have hN : ¬ (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).Nonempty := by
    intro hne
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (2, i)), (1 : ℝ) := by simp
    rw [nbr_Xant n σ κ U i (fun _ => (1 : ℝ)), if_neg hh] at h1
    have h3 := Nat.cast_eq_zero.mp h1; have := hne.card_pos; omega
  rw [after_empty n σ κ _ _ hN]
  dsimp only
  rw [counts_erase]
  have h2 : selfDel U (Sum.inl (2, i)) = ev 2 := by simp [selfDel, hv]
  rw [h2]; abel

theorem D_Yiso (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (i : Fin n)
    (hv : (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U)
    (hh : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∉ U) :
    afterVec n σ κ (U, M) (Sum.inl (3, i)) - bombCounts (U, M) = -ev 3 := by
  have hN : ¬ (activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).Nonempty := by
    intro hne
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inl (3, i)), (1 : ℝ) := by simp
    rw [nbr_Yant n σ κ U i (fun _ => (1 : ℝ)), if_neg hh] at h1
    have h3 := Nat.cast_eq_zero.mp h1; have := hne.card_pos; omega
  rw [after_empty n σ κ _ _ hN]
  dsimp only
  rw [counts_erase]
  have h2 : selfDel U (Sum.inl (3, i)) = ev 3 := by simp [selfDel, hv]
  rw [h2]; abel

theorem D_Pint (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (j : Fin (satellites σ n))
    (hv : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U)
    (hq : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inr (0, j)) - bombCounts (U, M) =
      ev 7 - (ev 4 - ev 6) - ((hubClassCount U 0 : ℝ) + 1)⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 + ev 6) := by
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).Nonempty := by
    refine ⟨Sum.inr (1, j), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨hq, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card : ℝ) =
      (hubClassCount U 0 : ℝ) + 1 := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j)), (1 : ℝ) := by simp
    rw [h1, nbr_P n σ κ U j (fun _ => (1 : ℝ)), L1, if_pos hq]; simp
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_P n σ κ U j (selfDel (U.erase (Sum.inr (0, j)))), if_pos hq]
  have p2 : (∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inr (0, j))) (Sum.inl (0, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U then ev 0 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have h1 : selfDel (U.erase (Sum.inr (0, j))) (Sum.inr (1, j)) = ev 6 := by
    simp [selfDel, Finset.mem_erase, hq]
  have h2 : selfDel U (Sum.inr (0, j)) = ev 4 - ev 6 := by simp [selfDel, hv, hq]
  rw [p2, L1, h1, h2]; abel

theorem D_Qint (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M)) (j : Fin (satellites σ n))
    (hv : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U)
    (hq : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U) :
    afterVec n σ κ (U, M) (Sum.inr (1, j)) - bombCounts (U, M) =
      ev 7 - (ev 4 - ev 5) - ((hubClassCount U 1 : ℝ) + 1)⁻¹ •
        ((hubClassCount U 1 : ℝ) • ev 1 + ev 5) := by
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).Nonempty := by
    refine ⟨Sum.inr (0, j), ?_⟩
    unfold activeNeighbors; simp only [Finset.mem_filter]
    exact ⟨hq, by simp [doubleBomb, bombEdge]⟩
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card : ℝ) =
      (hubClassCount U 1 : ℝ) + 1 := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j)), (1 : ℝ) := by simp
    rw [h1, nbr_Q n σ κ U j (fun _ => (1 : ℝ)), L1, if_pos hq]; simp
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_Q n σ κ U j (selfDel (U.erase (Sum.inr (1, j)))), if_pos hq]
  have p2 : (∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inr (1, j))) (Sum.inl (1, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U then ev 1 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have h1 : selfDel (U.erase (Sum.inr (1, j))) (Sum.inr (0, j)) = ev 5 := by
    simp [selfDel, Finset.mem_erase, hq]
  have h2 : selfDel U (Sum.inr (1, j)) = ev 4 - ev 5 := by simp [selfDel, hv, hq]
  rw [p2, L1, h1, h2]; abel

theorem D_Plone (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M))
    (hX : 1 ≤ hubClassCount U 0) (j : Fin (satellites σ n))
    (hv : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U)
    (hq : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∉ U) :
    afterVec n σ κ (U, M) (Sum.inr (0, j)) - bombCounts (U, M) =
      ev 7 - ev 5 - (hubClassCount U 0 : ℝ)⁻¹ • ((hubClassCount U 0 : ℝ) • ev 0) := by
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card : ℝ) =
      (hubClassCount U 0 : ℝ) := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j)), (1 : ℝ) := by simp
    rw [h1, nbr_P n σ κ U j (fun _ => (1 : ℝ)), L1, if_neg hq]; simp
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).Nonempty := by
    apply Finset.card_pos.mp
    have : (1 : ℝ) ≤ hubClassCount U 0 := by exact_mod_cast hX
    have h2 : (0 : ℝ) < (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (0, j))).card := by
      rw [hcard]; linarith
    exact_mod_cast h2
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_P n σ κ U j (selfDel (U.erase (Sum.inr (0, j)))), if_neg hq]
  have p2 : (∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inr (0, j))) (Sum.inl (0, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (0, i') : BombVertex n (satellites σ n)) ∈ U then ev 0 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have h2 : selfDel U (Sum.inr (0, j)) = ev 5 := by simp [selfDel, hv, hq]
  rw [p2, L1, h2, add_zero]; abel

theorem D_Qlone (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M))
    (hY : 1 ≤ hubClassCount U 1) (j : Fin (satellites σ n))
    (hv : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U)
    (hq : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∉ U) :
    afterVec n σ κ (U, M) (Sum.inr (1, j)) - bombCounts (U, M) =
      ev 7 - ev 6 - (hubClassCount U 1 : ℝ)⁻¹ • ((hubClassCount U 1 : ℝ) • ev 1) := by
  have hcard : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card : ℝ) =
      (hubClassCount U 1 : ℝ) := by
    have h1 : ((activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card : ℝ) =
        ∑ w ∈ activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j)), (1 : ℝ) := by simp
    rw [h1, nbr_Q n σ κ U j (fun _ => (1 : ℝ)), L1, if_neg hq]; simp
  have hN : (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).Nonempty := by
    apply Finset.card_pos.mp
    have : (1 : ℝ) ≤ hubClassCount U 1 := by exact_mod_cast hY
    have h2 : (0 : ℝ) < (activeNeighbors (doubleBomb σ κ n) U (Sum.inr (1, j))).card := by
      rw [hcard]; linarith
    exact_mod_cast h2
  rw [after_nonempty n σ κ U M hS.2.2.1 _ hv hN, hcard,
    nbr_Q n σ κ U j (selfDel (U.erase (Sum.inr (1, j)))), if_neg hq]
  have p2 : (∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U
      then selfDel (U.erase (Sum.inr (1, j))) (Sum.inl (1, i')) else 0) =
      ∑ i' : Fin n, if (Sum.inl (1, i') : BombVertex n (satellites σ n)) ∈ U then ev 1 else 0 := by
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    split_ifs with h
    · simp [selfDel, Finset.mem_erase, h]
    · rfl
  have h2 : selfDel U (Sum.inr (1, j)) = ev 6 := by simp [selfDel, hv, hq]
  rw [p2, L1, h2, add_zero]; abel

theorem sum_over_U {E : Type} [AddCommMonoid E] (U : Finset (BombVertex n (satellites σ n)))
    (g : BombVertex n (satellites σ n) → E) :
    ∑ v ∈ U, g v = ∑ v, if v ∈ U then g v else 0 := by
  rw [← Finset.sum_filter]; congr 1; ext v; simp

theorem card_U (U : Finset (BombVertex n (satellites σ n))) (_hinv0 : ∀ i : Fin n,
    (Sum.inl ((0 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ U →
      (Sum.inl ((2 : Fin 4), i) : BombVertex n (satellites σ n)) ∈ U) :
    (U.card : ℝ) = activeMass (bombCounts (U, ∅)) := by
  have h1 : (U.card : ℝ) = ∑ v ∈ U, (1 : ℝ) := by simp
  rw [h1, sum_over_U, sum_univ_bomb, L1, L1, L1, L1, L3s, L3s']
  simp [activeMass, bombCounts]; ring

theorem sum_D (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M))
    (hX : 1 ≤ hubClassCount U 0) (hY : 1 ≤ hubClassCount U 1) :
    ∑ v ∈ U, (afterVec n σ κ (U, M) v - bombCounts (U, M)) =
      (hubClassCount U 0 : ℝ) • (ev 7 - ev 0 - ((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1) +
        hubClassCount U 1 + 1 + ((pairCount U true true : ℝ) + pairCount U true false))⁻¹ •
        (((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1)) • ev 0 +
          (hubClassCount U 1 : ℝ) • ev 1 + ev 2 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 6) + (pairCount U true false : ℝ) • ev 5))) +
      (hubClassCount U 1 : ℝ) • (ev 7 - ev 1 - ((hubClassCount U 0 : ℝ) +
        (if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1) + 1 +
        ((pairCount U true true : ℝ) + pairCount U false true))⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 +
          ((if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1)) • ev 1 + ev 3 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 5) + (pairCount U false true : ℝ) • ev 6))) +
      ((hubClassCount U 0 : ℝ) • (ev 7 - ev 2 - ev 0) +
        ((hubClassCount U 2 : ℝ) - hubClassCount U 0) • (-ev 2)) +
      ((hubClassCount U 1 : ℝ) • (ev 7 - ev 3 - ev 1) +
        ((hubClassCount U 3 : ℝ) - hubClassCount U 1) • (-ev 3)) +
      ((pairCount U true true : ℝ) • (ev 7 - (ev 4 - ev 6) - ((hubClassCount U 0 : ℝ) + 1)⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 + ev 6)) +
        (pairCount U true false : ℝ) • (ev 7 - ev 5 - (hubClassCount U 0 : ℝ)⁻¹ •
          ((hubClassCount U 0 : ℝ) • ev 0))) +
      ((pairCount U true true : ℝ) • (ev 7 - (ev 4 - ev 5) - ((hubClassCount U 1 : ℝ) + 1)⁻¹ •
        ((hubClassCount U 1 : ℝ) • ev 1 + ev 5)) +
        (pairCount U false true : ℝ) • (ev 7 - ev 6 - (hubClassCount U 1 : ℝ)⁻¹ •
          ((hubClassCount U 1 : ℝ) • ev 1))) := by
  rw [sum_over_U, sum_univ_bomb]
  have c0 : (∑ i : Fin n, if (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inl (0, i)) - bombCounts (U, M) else 0) =
      ∑ i : Fin n, if (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U then
      (ev 7 - ev 0 - ((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1) +
        hubClassCount U 1 + 1 + ((pairCount U true true : ℝ) + pairCount U true false))⁻¹ •
        (((if κ then 1 else 0) * ((hubClassCount U 0 : ℝ) - 1)) • ev 0 +
          (hubClassCount U 1 : ℝ) • ev 1 + ev 2 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 6) + (pairCount U true false : ℝ) • ev 5))) else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U
    · simp only [h, ↓reduceIte]; exact D_Xhub n σ κ U M hS i h
    · simp only [h, ↓reduceIte]
  have c1 : (∑ i : Fin n, if (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inl (1, i)) - bombCounts (U, M) else 0) =
      ∑ i : Fin n, if (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U then
      (ev 7 - ev 1 - ((hubClassCount U 0 : ℝ) +
        (if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1) + 1 +
        ((pairCount U true true : ℝ) + pairCount U false true))⁻¹ •
        ((hubClassCount U 0 : ℝ) • ev 0 +
          ((if κ then 1 else 0) * ((hubClassCount U 1 : ℝ) - 1)) • ev 1 + ev 3 +
          ((pairCount U true true : ℝ) • (ev 4 - ev 5) + (pairCount U false true : ℝ) • ev 6))) else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U
    · simp only [h, ↓reduceIte]; exact D_Yhub n σ κ U M hS i h
    · simp only [h, ↓reduceIte]
  have c2 : (∑ i : Fin n, if (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inl (2, i)) - bombCounts (U, M) else 0) =
      ∑ i : Fin n, if (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U then
        (if (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U then ev 7 - ev 2 - ev 0 else -ev 2)
        else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (Sum.inl (2, i) : BombVertex n (satellites σ n)) ∈ U <;> by_cases h' : (Sum.inl (0, i) : BombVertex n (satellites σ n)) ∈ U <;>
      simp only [h, h', ↓reduceIte]
    · exact D_Xatt n σ κ U M hS i h h'
    · exact D_Xiso n σ κ U M i h h'
  have c3 : (∑ i : Fin n, if (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inl (3, i)) - bombCounts (U, M) else 0) =
      ∑ i : Fin n, if (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U then
        (if (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U then ev 7 - ev 3 - ev 1 else -ev 3)
        else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : (Sum.inl (3, i) : BombVertex n (satellites σ n)) ∈ U <;> by_cases h' : (Sum.inl (1, i) : BombVertex n (satellites σ n)) ∈ U <;>
      simp only [h, h', ↓reduceIte]
    · exact D_Yatt n σ κ U M hS i h h'
    · exact D_Yiso n σ κ U M i h h'
  have c4 : (∑ j : Fin (satellites σ n), if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inr (0, j)) - bombCounts (U, M) else 0) =
      ∑ j : Fin (satellites σ n), if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U then
        (if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U then
          ev 7 - (ev 4 - ev 6) - ((hubClassCount U 0 : ℝ) + 1)⁻¹ •
            ((hubClassCount U 0 : ℝ) • ev 0 + ev 6)
        else ev 7 - ev 5 - (hubClassCount U 0 : ℝ)⁻¹ • ((hubClassCount U 0 : ℝ) • ev 0))
        else 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U <;> by_cases h' : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U <;>
      simp only [h, h', ↓reduceIte]
    · exact D_Pint n σ κ U M hS j h h'
    · exact D_Plone n σ κ U M hS hX j h h'
  have c5 : (∑ j : Fin (satellites σ n), if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U then
      afterVec n σ κ (U, M) (Sum.inr (1, j)) - bombCounts (U, M) else 0) =
      ∑ j : Fin (satellites σ n), if (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U then
        (if (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U then
          ev 7 - (ev 4 - ev 5) - ((hubClassCount U 1 : ℝ) + 1)⁻¹ •
            ((hubClassCount U 1 : ℝ) • ev 1 + ev 5)
        else ev 7 - ev 6 - (hubClassCount U 1 : ℝ)⁻¹ • ((hubClassCount U 1 : ℝ) • ev 1))
        else 0 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : (Sum.inr (1, j) : BombVertex n (satellites σ n)) ∈ U <;> by_cases h' : (Sum.inr (0, j) : BombVertex n (satellites σ n)) ∈ U <;>
      simp only [h, h', ↓reduceIte]
    · exact D_Qint n σ κ U M hS j h h'
    · exact D_Qlone n σ κ U M hS hY j h h'
  rw [c0, c1, c2, c3, c4, c5, L1, L1, L2 U 0 2 hS.1, L2 U 1 3 hS.2.1, L3, L3']

theorem drift_vec (U : Finset (BombVertex n (satellites σ n)))
    (M : Finset (Sym2 (BombVertex n (satellites σ n)))) (hS : BombInv (U, M))
    (hX : 1 ≤ hubClassCount U 0) (hY : 1 ≤ hubClassCount U 1) (i : Fin 8) :
    pexp (stepLaw (doubleBomb σ κ n) none (U, M)) (fun S' => bombCounts S' i) - bombCounts (U, M) i =
      ((U.card : ℝ)⁻¹ • ∑ v ∈ U, (afterVec n σ κ (U, M) v - bombCounts (U, M))) i := by
  have hU : U.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne; simp [hubClassCount] at hX
  rw [pexp_counts n σ κ _ hU i]
  have hc : (U.card : ℝ) ≠ 0 := by have := hU.card_pos; positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]
  simp

end FLHelp_drift

open FLHelp_drift in
theorem solution (σ : ℝ) (κ : Bool) (n : ℕ)
    (S : RunState (BombVertex n (satellites σ n))) (hS : BombInv S)
    (h0 : 1 ≤ hubClassCount S.1 0) (h1 : 1 ≤ hubClassCount S.1 1) (i : Fin 8) :
    pexp (stepLaw (doubleBomb σ κ n) none S) (fun S' => bombCounts S' i) - bombCounts S i =
      exactDrift κ (bombCounts S) i := by
  obtain ⟨U, M⟩ := S
  rw [drift_vec n σ κ U M hS h0 h1 i, sum_D n σ κ U M hS h0 h1, card_U n σ U hS.1]
  have hb : ∀ M' : Finset (Sym2 (BombVertex n (satellites σ n))), bombCounts (U, M') =
      ![(hubClassCount U 0 : ℝ), (hubClassCount U 1 : ℝ), (hubClassCount U 2 : ℝ),
        (hubClassCount U 3 : ℝ), (pairCount U true true : ℝ), (pairCount U true false : ℝ),
        (pairCount U false true : ℝ), (M'.card : ℝ)] := fun _ => rfl
  rw [hb, hb]
  have hX : (1 : ℝ) ≤ hubClassCount U 0 := by exact_mod_cast h0
  have hY : (1 : ℝ) ≤ hubClassCount U 1 := by exact_mod_cast h1
  have hW0 : (0 : ℝ) ≤ hubClassCount U 2 := by positivity
  have hW1 : (0 : ℝ) ≤ hubClassCount U 3 := by positivity
  have hN11 : (0 : ℝ) ≤ pairCount U true true := by positivity
  have hN10 : (0 : ℝ) ≤ pairCount U true false := by positivity
  have hN01 : (0 : ℝ) ≤ pairCount U false true := by positivity
  generalize (hubClassCount U 0 : ℝ) = HX at *
  generalize (hubClassCount U 1 : ℝ) = HY at *
  generalize (hubClassCount U 2 : ℝ) = WX at *
  generalize (hubClassCount U 3 : ℝ) = WY at *
  generalize (pairCount U true true : ℝ) = N11 at *
  generalize (pairCount U true false : ℝ) = N10 at *
  generalize (pairCount U false true : ℝ) = N01 at *
  have nz0 : HX + HY + WX + WY + 2 * N11 + N10 + N01 ≠ 0 := ne_of_gt (by linarith)
  have nz1 : HX + 1 + (N11 + N01) ≠ 0 := ne_of_gt (by linarith)
  have nz2 : HY + 1 + (N11 + N10) ≠ 0 := ne_of_gt (by linarith)
  have nz3 : HX - 1 + HY + 1 + (N11 + N10) ≠ 0 := ne_of_gt (by linarith)
  have nz4 : HX + (HY - 1) + 1 + (N11 + N01) ≠ 0 := ne_of_gt (by linarith)
  have nz5 : HX + 1 ≠ 0 := ne_of_gt (by linarith)
  have nz6 : HY + 1 ≠ 0 := ne_of_gt (by linarith)
  have nz7 : HX ≠ 0 := ne_of_gt (by linarith)
  have nz8 : HY ≠ 0 := ne_of_gt (by linarith)
  have nz9 : 1 + HX + N11 + N01 ≠ 0 := ne_of_gt (by linarith)
  have nz10 : 1 + HY + N11 + N10 ≠ 0 := ne_of_gt (by linarith)
  have nz11 : HX + HY + N11 + N10 ≠ 0 := ne_of_gt (by linarith)
  have nz12 : HY + HX + N11 + N01 ≠ 0 := ne_of_gt (by linarith)
  fin_cases i <;> cases κ <;> simp [exactDrift, activeMass, ev, Pi.single_apply]
  all_goals field_simp
  all_goals ring
