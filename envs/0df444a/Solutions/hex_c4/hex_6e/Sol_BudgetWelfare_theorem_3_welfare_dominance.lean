-- Prove2me | solution 1 for BudgetWelfare.theorem_3_welfare_dominance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:10.823113+00:00
-- url     : https://prove2.me/submissions/34440578-2585-4660-8597-8f43cff4ce6c

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
import Definitions.hex_e5.hex_40.Def_BudgetWelfare_NamedMechanisms
import Definitions.hex_8c.hex_cb.Def_BudgetWelfare_UtilProp
import Definitions.hex_fd.hex_67.Def_BudgetWelfare_SMProportional
import Definitions.hex_c6.hex_6f.Def_BudgetWelfare_Dominance
namespace BudgetWelfare
open Finset
namespace CoreAux
theorem sorted (l : List ℝ) : List.Pairwise (· ≤ ·) (sortedVals l) :=
  List.pairwise_insertionSort _ _
theorem sorted_getElem_le_iff (s : List ℝ) (hs : List.Pairwise (· ≤ ·) s) (r : ℕ)
    (hr : r < s.length) (v : ℝ) :
    s[r] ≤ v ↔ r + 1 ≤ s.countP (fun x => decide (x ≤ v)) := by
  constructor
  · intro h
    have htk : (s.take (r + 1)).countP (fun x => decide (x ≤ v)) = r + 1 := by
      have hlen : (s.take (r + 1)).length = r + 1 := by simp; omega
      refine (List.countP_eq_length.2 ?_).trans hlen
      intro a ha
      rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      simp only [List.getElem_take, decide_eq_true_eq]
      have hi' : i < r + 1 := by simp at hi; omega
      rcases Nat.lt_or_ge i r with h1 | h1
      · exact le_trans (List.pairwise_iff_getElem.1 hs i r (by omega) hr h1) h
      · have : i = r := by omega
        subst this; exact h
    rw [← htk]
    exact (List.take_sublist _ _).countP_le
  · intro h
    by_contra hlt
    push Not at hlt
    have hsplit := List.take_append_drop r s
    have hdrop : (s.drop r).countP (fun x => decide (x ≤ v)) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      rw [List.mem_iff_getElem] at ha
      obtain ⟨i, hi, rfl⟩ := ha
      simp only [List.getElem_drop, decide_eq_true_eq, not_le]
      have hi' : r + i < s.length := by simp at hi; omega
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; simpa using hlt
      · exact lt_of_lt_of_le hlt (List.pairwise_iff_getElem.1 hs r (r + i) hr hi' (by omega))
    have htake : (s.take r).countP (fun x => decide (x ≤ v)) ≤ r := by
      calc _ ≤ (s.take r).length := List.countP_le_length
        _ ≤ r := by simp
    have : s.countP (fun x => decide (x ≤ v)) ≤ r := by
      rw [← hsplit, List.countP_append, hdrop]; omega
    omega
theorem countP_ofFn_card {n : ℕ} (f : Fin n → ℝ) (q : ℝ → Prop) [DecidablePred q] :
    (List.ofFn f).countP (fun x => decide (q x)) = (Finset.univ.filter (fun i => q (f i))).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    by_cases h : q (f 0) <;> simp [h, add_comm]
theorem getD_prop (l : List ℝ) (p : ℝ → Prop) (hl : ∀ x ∈ l, p x) (h0 : p 0) (r : ℕ) :
    p ((sortedVals l).getD r 0) := by
  by_cases hr : r < (sortedVals l).length
  · rw [List.getD_eq_getElem _ _ hr]
    exact hl _ ((List.perm_insertionSort _ _).subset (List.getElem_mem hr))
  · rw [List.getD_eq_default _ _ (by omega)]; exact h0
theorem sum_map_eq_sum_Icc (s : List ℝ) (g : ℝ → ℝ) :
    (s.map g).sum = ∑ k ∈ Finset.Icc 1 s.length, g (s.getD (k - 1) 0) := by
  have h1 : (s.map g).sum = ∑ i : Fin s.length, g s[i] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := s)]
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  have h2 : ∑ i : Fin s.length, g s[i] = ∑ i : Fin s.length, g (s.getD (i : ℕ) 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ i.2]; rfl
  rw [h1, h2, Fin.sum_univ_eq_sum_range (fun k => g (s.getD k 0))]
  have : Finset.Icc 1 s.length = Finset.Ico 1 (s.length + 1) := rfl
  rw [this, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by simp) fun k _ => ?_
  congr 2; omega
end CoreAux
theorem sortedVals_length (l : List ℝ) : (sortedVals l).length = l.length := by
  exact List.length_insertionSort _ _
theorem sortedVals_perm (l : List ℝ) : (sortedVals l).Perm l := by
  exact List.perm_insertionSort _ _
theorem sortedVals_getD_le_iff (l : List ℝ) (r : ℕ) (hr : r < l.length) (v : ℝ) :
    (sortedVals l).getD r 0 ≤ v ↔ r + 1 ≤ l.countP (fun x => decide (x ≤ v)) := by
  have hr' : r < (sortedVals l).length := by rw [sortedVals_length]; exact hr
  rw [List.getD_eq_getElem _ _ hr', CoreAux.sorted_getElem_le_iff _ (CoreAux.sorted l) r hr' v,
    (sortedVals_perm l).countP_eq]
theorem lt_sortedVals_getD_iff (l : List ℝ) (r : ℕ) (hr : r < l.length) (v : ℝ) :
    v < (sortedVals l).getD r 0 ↔ l.length - r ≤ l.countP (fun x => decide (v < x)) := by
  have h := sortedVals_getD_le_iff l r hr v
  have hc := List.length_eq_countP_add_countP (fun x => decide (x ≤ v)) (l := l)
  have he : l.countP (fun a => decide ¬(decide (a ≤ v)) = true) = l.countP (fun x => decide (v < x)) := by
    congr 1; funext x; simp
  rw [he] at hc
  constructor
  · intro hlt
    have : ¬ (r + 1 ≤ l.countP (fun x => decide (x ≤ v))) := fun h' => absurd (h.2 h') (not_le.2 hlt)
    omega
  · intro hle
    by_contra hn
    push Not at hn
    have := h.1 hn
    omega
theorem sortedVals_getD_mem (l : List ℝ) (r : ℕ) (hr : r < l.length) :
    (sortedVals l).getD r 0 ∈ l := by
  have hr' : r < (sortedVals l).length := by rw [sortedVals_length]; exact hr
  rw [List.getD_eq_getElem _ _ hr']
  exact (sortedVals_perm l).subset (List.getElem_mem hr')
theorem sortedVals_getD_mono (l : List ℝ) {r s : ℕ} (hrs : r ≤ s) (hs : s < l.length) :
    (sortedVals l).getD r 0 ≤ (sortedVals l).getD s 0 := by
  have hs' : s < (sortedVals l).length := by rw [sortedVals_length]; exact hs
  rw [List.getD_eq_getElem _ _ (lt_of_le_of_lt hrs hs'), List.getD_eq_getElem _ _ hs']
  rcases Nat.lt_or_ge r s with h | h
  · exact List.pairwise_iff_getElem.1 (CoreAux.sorted l) r s _ hs' h
  · have : r = s := by omega
    subst this; exact le_rfl
theorem vote_nonneg {n m : ℕ} (P : Profile n m) (i : Fin n) (j : Fin m) : 0 ≤ vote P i j := by
  exact (P i).2.1 j
theorem vote_le_one {n m : ℕ} (P : Profile n m) (i : Fin n) (j : Fin m) : vote P i j ≤ 1 := by
  have h := (P i).2
  calc vote P i j = (P i).1 j := rfl
    _ ≤ ∑ j', (P i).1 j' := Finset.single_le_sum (fun j' _ => h.1 j') (Finset.mem_univ j)
    _ = 1 := h.2
theorem sum_vote {n m : ℕ} (P : Profile n m) (i : Fin n) : ∑ j, vote P i j = 1 := by
  exact (P i).2.2
theorem mu_zero {n m : ℕ} (P : Profile n m) (j : Fin m) : mu P 0 j = 0 := by
  simp [mu]
theorem mu_nonneg {n m : ℕ} (P : Profile n m) (k : ℕ) (j : Fin m) : 0 ≤ mu P k j := by
  unfold mu
  split_ifs
  · exact le_rfl
  · apply CoreAux.getD_prop _ (fun x => 0 ≤ x) _ le_rfl
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact vote_nonneg P i j
theorem mu_le_one {n m : ℕ} (P : Profile n m) (k : ℕ) (j : Fin m) : mu P k j ≤ 1 := by
  unfold mu
  split_ifs
  · exact zero_le_one
  · apply CoreAux.getD_prop _ (fun x => x ≤ 1) _ zero_le_one
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact vote_le_one P i j
theorem mu_le_iff {n m : ℕ} (P : Profile n m) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (j : Fin m)
    (v : ℝ) : mu P k j ≤ v ↔ k ≤ (univ.filter (fun i => vote P i j ≤ v)).card := by
  have hk0 : k ≠ 0 := by omega
  simp only [mu, hk0, if_false]
  rw [sortedVals_getD_le_iff _ _ (by simp; omega), CoreAux.countP_ofFn_card]
  omega
theorem lt_mu_iff {n m : ℕ} (P : Profile n m) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (j : Fin m)
    (v : ℝ) : v < mu P k j ↔ n + 1 - k ≤ (univ.filter (fun i => v < vote P i j)).card := by
  have hk0 : k ≠ 0 := by omega
  simp only [mu, hk0, if_false]
  rw [lt_sortedVals_getD_iff _ _ (by simp; omega),
    CoreAux.countP_ofFn_card (fun i => vote P i j) (fun x => v < x)]
  simp only [List.length_ofFn]
  constructor <;> intro h <;> omega
theorem mu_mono {n m : ℕ} (P : Profile n m) (j : Fin m) {k k' : ℕ} (hkk' : k ≤ k')
    (hk' : k' ≤ n) : mu P k j ≤ mu P k' j := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; rw [mu_zero]; exact mu_nonneg P k' j
  · have hk0 : k ≠ 0 := by omega
    have hk0' : k' ≠ 0 := by omega
    simp only [mu, hk0, hk0', if_false]
    exact sortedVals_getD_mono _ (by omega) (by simp; omega)
theorem exists_vote_eq_mu {n m : ℕ} (P : Profile n m) {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (j : Fin m) : ∃ i, vote P i j = mu P k j := by
  have hk0 : k ≠ 0 := by omega
  simp only [mu, hk0, if_false]
  obtain ⟨i, hi⟩ := List.mem_ofFn.1 (sortedVals_getD_mem (List.ofFn fun i => vote P i j) (k - 1)
    (by simp; omega))
  exact ⟨i, hi⟩
theorem vote_le_mu_n {n m : ℕ} (P : Profile n m) (i : Fin n) (j : Fin m) :
    vote P i j ≤ mu P n j := by
  have hn : 1 ≤ n := by have := i.2; omega
  have h := (mu_le_iff P hn le_rfl j (mu P n j)).1 le_rfl
  have hc : (univ.filter (fun i => vote P i j ≤ mu P n j)) = univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    simpa using h
  have : i ∈ univ.filter (fun i => vote P i j ≤ mu P n j) := by rw [hc]; exact Finset.mem_univ i
  exact (Finset.mem_filter.1 this).2
theorem one_le_sum_mu_n {n m : ℕ} (hn : 1 ≤ n) (P : Profile n m) : 1 ≤ ∑ j, mu P n j := by
  calc (1 : ℝ) = ∑ j, vote P ⟨0, hn⟩ j := (sum_vote P _).symm
    _ ≤ ∑ j, mu P n j := Finset.sum_le_sum fun j _ => vote_le_mu_n P _ j
theorem sum_min_vote_eq_sum_min_mu {n m : ℕ} (P : Profile n m) (j : Fin m) (x : ℝ) :
    ∑ i, min (vote P i j) x = ∑ k ∈ Icc 1 n, min (mu P k j) x := by
  have h1 : ∑ i, min (vote P i j) x = ((List.ofFn fun i => vote P i j).map (fun y => min y x)).sum := by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [h1, ((sortedVals_perm _).map _).sum_eq.symm, CoreAux.sum_map_eq_sum_Icc, sortedVals_length,
    List.length_ofFn]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by simp at hk; omega
  simp [mu, hk0]
theorem welfare_eq_sum_layers {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) :
    welfare P a = ∑ k ∈ Icc 1 n, overlap a (fun j => mu P k j) := by
  unfold welfare utility overlap
  rw [Finset.sum_comm]
  have : ∀ j, ∑ i, min (vote P i j) (a j) = ∑ k ∈ Icc 1 n, min (a j) (mu P k j) := fun j => by
    rw [sum_min_vote_eq_sum_min_mu]
    exact Finset.sum_congr rfl fun k _ => min_comm _ _
  simp_rw [this]
  exact Finset.sum_comm
end BudgetWelfare
namespace BudgetWelfare
noncomputable def medAt {n m : ℕ} (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) : ℝ :=
  med ((List.range (n + 1)).map φ ++ List.ofFn (fun i => vote P i j))
theorem phantomMedian_eq_medAt {n m : ℕ} (f : ℕ → ℝ → ℝ) (P : Profile n m) (t : ℝ) (j : Fin m) :
    phantomMedian f P t j = medAt (fun k => f k t) P j := rfl
namespace MP1
open Finset
theorem countP_eq_sum {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = (l.map (fun x => if p x = true then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.countP_cons, h, ih] <;> omega
theorem countP_ofFn {n : ℕ} (g : Fin n → ℝ) (p : ℝ → Bool) :
    (List.ofFn g).countP p = (univ.filter (fun i => p (g i) = true)).card := by
  rw [countP_eq_sum, Finset.card_filter, List.map_ofFn, List.sum_ofFn]
  rfl
theorem countP_range_map (n : ℕ) (φ : ℕ → ℝ) (p : ℝ → Bool) :
    ((List.range n).map φ).countP p = ((range n).filter (fun k => p (φ k) = true)).card := by
  rw [countP_eq_sum, Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append,
      Finset.sum_range_succ, ih]; simp
theorem med_le_iff' (l : List ℝ) (n : ℕ) (hl : l.length = 2 * n + 1) (v : ℝ) :
    med l ≤ v ↔ n + 1 ≤ l.countP (fun x => decide (x ≤ v)) := by
  unfold med
  have : l.length / 2 = n := by omega
  rw [this]
  exact sortedVals_getD_le_iff l n (by omega) v
theorem lt_med_iff' (l : List ℝ) (n : ℕ) (hl : l.length = 2 * n + 1) (v : ℝ) :
    v < med l ↔ n + 1 ≤ l.countP (fun x => decide (v < x)) := by
  unfold med
  have : l.length / 2 = n := by omega
  rw [this, lt_sortedVals_getD_iff l n (by omega) v, hl]
  constructor <;> intro h <;> omega
theorem countP_lt_add_le (l : List ℝ) (v : ℝ) :
    l.countP (fun x => decide (x < v)) + l.countP (fun x => decide (v ≤ x)) = l.length := by
  rw [List.length_eq_countP_add_countP (fun x => decide (x < v))]
  congr 1
  apply List.countP_congr
  intro x _; simp
theorem le_med_iff' (l : List ℝ) (n : ℕ) (hl : l.length = 2 * n + 1) (v : ℝ) :
    v ≤ med l ↔ n + 1 ≤ l.countP (fun x => decide (v ≤ x)) := by
  have hc := countP_lt_add_le l v
  constructor
  · intro hv
    by_contra hcon
    push Not at hcon
    have h1 : n + 1 ≤ l.countP (fun x => decide (x < v)) := by omega
    have hne : (l.toFinset.filter (· < v)).Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty] at he
      have : l.countP (fun x => decide (x < v)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hxv
        have : x ∈ l.toFinset.filter (· < v) := by simp [hx, of_decide_eq_true hxv]
        rw [he] at this; simp at this
      omega
    set w := (l.toFinset.filter (· < v)).max' hne with hw
    have hwm := Finset.max'_mem _ hne
    rw [← hw] at hwm
    have hwv : w < v := (Finset.mem_filter.1 hwm).2
    have h2 : l.countP (fun x => decide (x < v)) ≤ l.countP (fun x => decide (x ≤ w)) := by
      apply List.countP_mono_left
      intro x hx hxv
      have : x ∈ l.toFinset.filter (· < v) := by simp [hx, of_decide_eq_true hxv]
      have := Finset.le_max' _ x this
      simpa [← hw] using this
    have : med l ≤ w := (med_le_iff' l n hl w).2 (by omega)
    linarith
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 := (med_le_iff' l n hl (med l)).1 le_rfl
    have h2 : l.countP (fun x => decide (x ≤ med l)) ≤ l.countP (fun x => decide (x < v)) := by
      apply List.countP_mono_left
      intro x _ hx
      have := of_decide_eq_true hx
      simp; linarith
    omega
variable {n m : ℕ}
theorem medAt_len (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) :
    ((List.range (n + 1)).map φ ++ List.ofFn (fun i => vote P i j)).length = 2 * n + 1 := by
  simp; omega
theorem countP_medList (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (q : ℝ → Prop) [DecidablePred q] :
    ((List.range (n + 1)).map φ ++ List.ofFn (fun i => vote P i j)).countP (fun x => decide (q x)) =
      ((range (n + 1)).filter (fun k => q (φ k))).card + (univ.filter (fun i => q (vote P i j))).card := by
  rw [List.countP_append, countP_range_map, countP_ofFn]
  simp only [decide_eq_true_eq]
theorem medAt_le_iff (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (v : ℝ) :
    medAt φ P j ≤ v ↔ n + 1 ≤ ((range (n + 1)).filter (fun k => φ k ≤ v)).card +
      (univ.filter (fun i => vote P i j ≤ v)).card := by
  unfold medAt; rw [med_le_iff' _ n (medAt_len φ P j), countP_medList φ P j (fun x => x ≤ v)]
theorem lt_medAt_iff (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (v : ℝ) :
    v < medAt φ P j ↔ n + 1 ≤ ((range (n + 1)).filter (fun k => v < φ k)).card +
      (univ.filter (fun i => v < vote P i j)).card := by
  unfold medAt; rw [lt_med_iff' _ n (medAt_len φ P j), countP_medList φ P j (fun x => v < x)]
theorem le_medAt_iff (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (v : ℝ) :
    v ≤ medAt φ P j ↔ n + 1 ≤ ((range (n + 1)).filter (fun k => v ≤ φ k)).card +
      (univ.filter (fun i => v ≤ vote P i j)).card := by
  unfold medAt; rw [le_med_iff' _ n (medAt_len φ P j), countP_medList φ P j (fun x => v ≤ x)]
theorem medAt_le_add (φ ψ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ k ≤ n, φ k ≤ ψ k + ε) : medAt φ P j ≤ medAt ψ P j + ε := by
  rw [medAt_le_iff]
  have h0 := (medAt_le_iff ψ P j (medAt ψ P j)).1 le_rfl
  have h1 : ((range (n + 1)).filter (fun k => ψ k ≤ medAt ψ P j)).card ≤
      ((range (n + 1)).filter (fun k => φ k ≤ medAt ψ P j + ε)).card := by
    apply card_le_card; intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    exact ⟨hk.1, by linarith [h k (by omega)]⟩
  have h2 : (univ.filter (fun i => vote P i j ≤ medAt ψ P j)).card ≤
      (univ.filter (fun i => vote P i j ≤ medAt ψ P j + ε)).card := by
    apply card_le_card; intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith
  omega
theorem medAt_mono (φ ψ : ℕ → ℝ) (P : Profile n m) (j : Fin m)
    (h : ∀ k ≤ n, φ k ≤ ψ k) : medAt φ P j ≤ medAt ψ P j := by
  have := medAt_le_add φ ψ P j 0 le_rfl (fun k hk => by linarith [h k hk])
  linarith
theorem medAt_nonneg (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (h : ∀ k ≤ n, 0 ≤ φ k) :
    0 ≤ medAt φ P j := by
  rw [le_medAt_iff]
  have h1 : ((range (n + 1)).filter (fun k => 0 ≤ φ k)).card = n + 1 := by
    rw [filter_true_of_mem (fun k hk => h k (by simp at hk; omega))]; simp
  omega
theorem medAt_le_zero (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m) (h : ∀ k ≤ n, φ k ≤ 0) :
    medAt φ P j ≤ 0 := by
  rw [medAt_le_iff]
  have h1 : ((range (n + 1)).filter (fun k => φ k ≤ 0)).card = n + 1 := by
    rw [filter_true_of_mem (fun k hk => h k (by simp at hk; omega))]; simp
  omega
theorem continuousOn_phantomMedian (f : ℕ → ℝ → ℝ) (hf : ∀ k ≤ n, ContinuousOn (f k) (Set.Icc 0 1))
    (P : Profile n m) (j : Fin m) :
    ContinuousOn (fun t => phantomMedian f P t j) (Set.Icc 0 1) := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hall : ∀ᶠ y in nhdsWithin x (Set.Icc 0 1), ∀ k ∈ range (n + 1), dist (f k y) (f k x) < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have := (hf k (by simp at hk; omega)) x hx
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at this
    exact this (ε / 2) (by linarith)
  filter_upwards [hall] with y hy
  have hk : ∀ k ≤ n, |f k y - f k x| ≤ ε / 2 := fun k hkn =>
    le_of_lt (by have := hy k (by simp; omega); rwa [Real.dist_eq] at this)
  have a1 := medAt_le_add (fun k => f k y) (fun k => f k x) P j (ε / 2) (by linarith)
    (fun k hkn => by have := hk k hkn; rw [abs_le] at this; linarith)
  have a2 := medAt_le_add (fun k => f k x) (fun k => f k y) P j (ε / 2) (by linarith)
    (fun k hkn => by have := hk k hkn; rw [abs_le] at this; linarith)
  rw [Real.dist_eq, phantomMedian_eq_medAt, phantomMedian_eq_medAt, abs_lt]
  constructor <;> linarith
theorem count_lt_ge (hn : 1 ≤ n) (v : ℝ) (hv : 0 ≤ v) :
    (n : ℝ) * (1 - v) ≤ ((range (n + 1)).filter (fun k : ℕ => v < ((n : ℝ) - (k : ℝ)) / n)).card := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hx : (n : ℝ) * (1 - v) ≤ 0
  · exact le_trans hx (Nat.cast_nonneg _)
  push Not at hx
  have hxn : (n : ℝ) * (1 - v) ≤ n := by nlinarith
  have hc : ⌈(n : ℝ) * (1 - v)⌉₊ ≤ n := by
    rw [Nat.ceil_le]; exact hxn
  have hsub : range ⌈(n : ℝ) * (1 - v)⌉₊ ⊆ (range (n + 1)).filter (fun k : ℕ => v < ((n : ℝ) - (k : ℝ)) / n) := by
    intro k hk
    rw [mem_range, Nat.lt_ceil] at hk
    simp only [mem_filter, mem_range]
    refine ⟨?_, ?_⟩
    · have : (k : ℝ) < n + 1 := by linarith
      exact_mod_cast this
    · rw [lt_div_iff₀ hnpos]; nlinarith
  calc (n : ℝ) * (1 - v) ≤ ⌈(n : ℝ) * (1 - v)⌉₊ := Nat.le_ceil _
    _ = ((range ⌈(n : ℝ) * (1 - v)⌉₊).card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card hsub
theorem votes_above_le (hn : 1 ≤ n) (φ : ℕ → ℝ) (P : Profile n m) (j : Fin m)
    (hφ : ∀ k ≤ n, 1 - (k : ℝ) / n ≤ φ k) (hφ0 : ∀ k ≤ n, 0 ≤ φ k) :
    ((univ.filter (fun i => medAt φ P j < vote P i j)).card : ℝ) ≤ n * medAt φ P j := by
  set v := medAt φ P j with hvdef
  have hv0 : 0 ≤ v := medAt_nonneg φ P j hφ0
  have hnot : ¬ v < medAt φ P j := lt_irrefl _
  rw [lt_medAt_iff] at hnot
  push Not at hnot
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := count_lt_ge hn v hv0
  have h2 : ((range (n + 1)).filter (fun k : ℕ => v < ((n : ℝ) - (k : ℝ)) / n)).card ≤
      ((range (n + 1)).filter (fun k => v < φ k)).card := by
    apply card_le_card; intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    refine ⟨hk.1, lt_of_lt_of_le hk.2 ?_⟩
    have := hφ k (by omega)
    rw [sub_div, div_self (ne_of_gt hnpos)]; exact this
  have h3 : (((range (n + 1)).filter (fun k => v < φ k)).card : ℝ) +
      ((univ.filter (fun i => v < vote P i j)).card : ℝ) ≤ n := by exact_mod_cast (by omega)
  have h2' : (((range (n + 1)).filter (fun k : ℕ => v < ((n : ℝ) - (k : ℝ)) / n)).card : ℝ) ≤
      ((range (n + 1)).filter (fun k => v < φ k)).card := by exact_mod_cast h2
  linarith
theorem sum_medAt_ge_one (hn : 1 ≤ n) (φ : ℕ → ℝ) (P : Profile n m)
    (hφ : ∀ k ≤ n, 1 - (k : ℝ) / n ≤ φ k) (hφ0 : ∀ k ≤ n, 0 ≤ φ k) :
    1 ≤ ∑ j, medAt φ P j := by
  by_contra hlt
  push Not at hlt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hex : ∀ i : Fin n, 1 ≤ (univ.filter (fun j => medAt φ P j < vote P i j)).card := by
    intro i
    have : ∑ j, medAt φ P j < ∑ j, vote P i j := by rw [sum_vote]; exact hlt
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt this
    exact Finset.card_pos.2 ⟨j, by simp [hj]⟩
  have hdc : ∑ j, ((univ.filter (fun i => medAt φ P j < vote P i j)).card : ℝ) =
      ∑ i, ((univ.filter (fun j => medAt φ P j < vote P i j)).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have hge : (n : ℝ) ≤ ∑ i, ((univ.filter (fun j => medAt φ P j < vote P i j)).card : ℝ) := by
    calc (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by exact_mod_cast hex i)
  have hle : ∑ j, ((univ.filter (fun i => medAt φ P j < vote P i j)).card : ℝ) ≤
      ∑ j, (n : ℝ) * medAt φ P j :=
    Finset.sum_le_sum (fun j _ => votes_above_le hn φ P j hφ hφ0)
  rw [← Finset.mul_sum] at hle
  nlinarith
end MP1
open MP1 in
theorem exists_normalizationTime {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (f : ℕ → ℝ → ℝ)
    (hf : IsPhantomSystem n f) (P : Profile n m) : ∃ t, IsNormalizationTime f P t := by
  obtain ⟨hmono, hcont, hmaps, h0, h1, hord⟩ := hf
  set S : ℝ → ℝ := fun t => ∑ j, phantomMedian f P t j with hS
  have hSc : ContinuousOn S (Set.Icc 0 1) :=
    continuousOn_finsetSum _ (fun j _ => continuousOn_phantomMedian f hcont P j)
  have hS0 : S 0 = 0 := by
    simp only [hS]
    apply Finset.sum_eq_zero
    intro j _
    rw [phantomMedian_eq_medAt]
    apply le_antisymm
    · exact medAt_le_zero _ P j (fun k hk => by rw [h0 k hk])
    · exact medAt_nonneg _ P j (fun k hk => by rw [h0 k hk])
  have hS1 : 1 ≤ S 1 := by
    simp only [hS, phantomMedian_eq_medAt]
    exact sum_medAt_ge_one hn _ P (fun k hk => h1 k hk)
      (fun k hk => (hmaps k hk (Set.right_mem_Icc.2 zero_le_one)).1)
  have hmem : (1 : ℝ) ∈ Set.Icc (S 0) (S 1) := ⟨by rw [hS0]; norm_num, hS1⟩
  obtain ⟨t, ht, hSt⟩ := intermediate_value_Icc zero_le_one hSc hmem
  exact ⟨t, ht, hSt⟩
open MP1 in
theorem MP1.phantomMedian_mono_t {n m : ℕ} (f : ℕ → ℝ → ℝ) (hf : IsPhantomSystem n f) (P : Profile n m)
    {t t' : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) (htt : t ≤ t') (j : Fin m) :
    phantomMedian f P t j ≤ phantomMedian f P t' j := by
  rw [phantomMedian_eq_medAt, phantomMedian_eq_medAt]
  exact medAt_mono _ _ P j (fun k hk => hf.1 k hk ht ht' htt)
theorem mpOutput_unique {n m : ℕ} (f : ℕ → ℝ → ℝ) (hf : IsPhantomSystem n f) (P : Profile n m)
    {a b : Fin m → ℝ} (ha : IsMPOutput f P a) (hb : IsMPOutput f P b) : a = b := by
  have key : ∀ t t', IsNormalizationTime f P t → IsNormalizationTime f P t' → t ≤ t' →
      (fun j => phantomMedian f P t j) = (fun j => phantomMedian f P t' j) := by
    intro t t' ht ht' htt
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), phantomMedian f P t j ≤ phantomMedian f P t' j :=
      fun j _ => MP1.phantomMedian_mono_t f hf P ht.1 ht'.1 htt j
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by rw [ht.2, ht'.2])
    funext j; exact heq j (Finset.mem_univ j)
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨t', ht', rfl⟩ := hb
  rcases le_total t t' with h | h
  · exact key t t' ht ht' h
  · exact (key t' t ht' ht h).symm
theorem movingPhantom_isMPOutput {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (F : ℕ → ℕ → ℝ → ℝ)
    (hF : IsPhantomSystem n (F n)) (P : Profile n m) :
    IsMPOutput (F n) P (movingPhantom F P) := by
  have h := exists_normalizationTime hn hm (F n) hF P
  unfold movingPhantom
  rw [dif_pos h]
  exact ⟨_, Classical.choose_spec h, rfl⟩
namespace MP1
open Finset
theorem anti_of_step {n : ℕ} (φ : ℕ → ℝ) (h : ∀ k < n, φ (k + 1) ≤ φ k) :
    ∀ k k', k ≤ k' → k' ≤ n → φ k' ≤ φ k := by
  intro k k' hkk' hk'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk'
  induction d with
  | zero => simp
  | succ d ih =>
    have := h (k + d) (by omega)
    have := ih (by omega) (by omega)
    rw [← add_assoc]; linarith
theorem claim1 {n m : ℕ} (P : Profile n m) (φ ψ : ℕ → ℝ) (j : Fin m)
    (hφa : ∀ k < n, φ (k + 1) ≤ φ k) (hψa : ∀ k < n, ψ (k + 1) ≤ ψ k)
    (s : ℕ) (hhi : ∀ k, s ≤ k → k ≤ n → φ k ≤ ψ k)
    (hBA : medAt ψ P j < medAt φ P j) :
    n + 1 ≤ s + (univ.filter (fun i => medAt φ P j ≤ vote P i j)).card := by
  by_contra hcon
  push Not at hcon
  set A := medAt φ P j with hA
  set c := (Finset.univ.filter (fun i => A ≤ vote P i j)).card with hc
  have hcn : c ≤ n := by
    calc c ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
      _ = n := by simp
  have h1 := (le_medAt_iff φ P j A).1 le_rfl
  rw [← hc] at h1
  have hφ : A ≤ φ (n - c) := by
    by_contra hlt
    push Not at hlt
    have hsub : (range (n + 1)).filter (fun k => A ≤ φ k) ⊆ range (n - c) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      by_contra hge
      push Not at hge
      have := anti_of_step φ hφa (n - c) k hge (by omega)
      linarith [hk.2]
    have := card_le_card hsub
    simp at this
    omega
  have hψ : A ≤ ψ (n - c) := le_trans hφ (hhi (n - c) (by omega) (by omega))
  have hsub2 : range (n - c + 1) ⊆ (range (n + 1)).filter (fun k => A ≤ ψ k) := by
    intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    exact ⟨by omega, le_trans hψ (anti_of_step ψ hψa k (n - c) (by omega) (by omega))⟩
  have h2 := card_le_card hsub2
  simp only [card_range] at h2
  have : A ≤ medAt ψ P j := by
    rw [le_medAt_iff, ← hc]; omega
  linarith
theorem claim2 {n m : ℕ} (P : Profile n m) (φ ψ : ℕ → ℝ) (j : Fin m)
    (hφa : ∀ k < n, φ (k + 1) ≤ φ k) (hψa : ∀ k < n, ψ (k + 1) ≤ ψ k)
    (s : ℕ) (hlo : ∀ k < s, ψ k ≤ φ k)
    (hAB : medAt φ P j < medAt ψ P j) :
    (univ.filter (fun i => medAt φ P j < vote P i j)).card + s ≤ n := by
  by_contra hcon
  push Not at hcon
  set A := medAt φ P j with hA
  set c := (Finset.univ.filter (fun i => A < vote P i j)).card with hc
  have hcn : c ≤ n := by
    calc c ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
      _ = n := by simp
  have h1 : ¬ A < medAt φ P j := lt_irrefl _
  rw [lt_medAt_iff, ← hc] at h1
  push Not at h1
  have hφ : φ (n - c) ≤ A := by
    by_contra hlt
    push Not at hlt
    have hsub : range (n - c + 1) ⊆ (range (n + 1)).filter (fun k => A < φ k) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      exact ⟨by omega, lt_of_lt_of_le hlt (anti_of_step φ hφa k (n - c) (by omega) (by omega))⟩
    have := card_le_card hsub
    simp only [card_range] at this
    omega
  have hψ : ψ (n - c) ≤ A := le_trans (hlo (n - c) (by omega)) hφ
  have hsub2 : Ico (n - c) (n + 1) ⊆ (range (n + 1)).filter (fun k => ψ k ≤ A) := by
    intro k hk
    simp only [mem_filter, mem_range, mem_Ico] at hk ⊢
    exact ⟨by omega, le_trans (anti_of_step ψ hψa (n - c) k hk.1 (by omega)) hψ⟩
  have h2 := card_le_card hsub2
  simp only [Nat.card_Ico] at h2
  have hcomp : (univ.filter (fun i => A < vote P i j)).card +
      (univ.filter (fun i => ¬ A < vote P i j)).card = n := by
    rw [card_filter_add_card_filter_not]; simp
  have hcomp' : (univ.filter (fun i => ¬ A < vote P i j)).card =
      (univ.filter (fun i => vote P i j ≤ A)).card := by
    congr 1; ext i; simp
  have : medAt ψ P j ≤ A := by
    rw [medAt_le_iff]; omega
  linarith
theorem welfare_eq_sum {n m : ℕ} (P : Profile n m) (a : Fin m → ℝ) :
    welfare P a = ∑ j, ∑ i, min (vote P i j) (a j) := by
  unfold welfare utility overlap
  exact Finset.sum_comm
end MP1
open MP1 in
theorem lemma4_welfare_le {n m : ℕ} (hn : 1 ≤ n) (P : Profile n m) (φ ψ : ℕ → ℝ)
    (hφa : ∀ k < n, φ (k + 1) ≤ φ k) (hψa : ∀ k < n, ψ (k + 1) ≤ ψ k)
    (hφ01 : ∀ k ≤ n, φ k ∈ Set.Icc (0 : ℝ) 1) (hψ01 : ∀ k ≤ n, ψ k ∈ Set.Icc (0 : ℝ) 1)
    (hφn : ∑ j, medAt φ P j = 1) (hψn : ∑ j, medAt ψ P j = 1)
    (s : ℕ) (hs : s ≤ n + 1) (hlo : ∀ k < s, ψ k ≤ φ k) (hhi : ∀ k, s ≤ k → k ≤ n → φ k ≤ ψ k) :
    welfare P (fun j => medAt ψ P j) ≤ welfare P (fun j => medAt φ P j) := by
  set K : ℝ := (n : ℝ) + 1 - s with hK
  have hcol : ∀ j, K * (medAt φ P j - medAt ψ P j) ≤
      ∑ i, (min (vote P i j) (medAt φ P j) - min (vote P i j) (medAt ψ P j)) := by
    intro j
    set A := medAt φ P j with hA
    set B := medAt ψ P j with hB
    rcases lt_trichotomy B A with hBA | hEq | hAB
    · have hc := claim1 P φ ψ j hφa hψa s hhi hBA
      rw [← hA] at hc
      set c := (Finset.univ.filter (fun i => A ≤ vote P i j)).card with hcdef
      have hKc : K ≤ c := by
        have : ((n : ℝ) + 1) ≤ s + c := by exact_mod_cast hc
        linarith
      have hpt : ∀ i, (if A ≤ vote P i j then A - B else 0) ≤
          min (vote P i j) A - min (vote P i j) B := by
        intro i
        split_ifs with h
        · rw [min_eq_right h, min_eq_right (by linarith)]
        · have : min (vote P i j) B ≤ min (vote P i j) A := min_le_min_left _ hBA.le
          linarith
      calc K * (A - B) ≤ c * (A - B) := mul_le_mul_of_nonneg_right hKc (by linarith)
        _ = ∑ i, (if A ≤ vote P i j then A - B else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hpt i)
    · rw [hEq]; simp
    · have hc := claim2 P φ ψ j hφa hψa s hlo hAB
      rw [← hA] at hc
      set c := (Finset.univ.filter (fun i => A < vote P i j)).card with hcdef
      have hKc : (c : ℝ) ≤ K := by
        have : (c : ℝ) + s ≤ n := by exact_mod_cast hc
        linarith
      have hpt : ∀ i, (if A < vote P i j then A - B else 0) ≤
          min (vote P i j) A - min (vote P i j) B := by
        intro i
        split_ifs with h
        · rw [min_eq_right h.le]
          linarith [min_le_right (vote P i j) B]
        · push Not at h
          rw [min_eq_left h, min_eq_left (by linarith)]; simp
      calc K * (A - B) ≤ c * (A - B) := by nlinarith
        _ = ∑ i, (if A < vote P i j then A - B else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hpt i)
  have htot : 0 ≤ welfare P (fun j => medAt φ P j) - welfare P (fun j => medAt ψ P j) := by
    rw [welfare_eq_sum, welfare_eq_sum, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    calc (0 : ℝ) = K * (∑ j, medAt φ P j - ∑ j, medAt ψ P j) := by rw [hφn, hψn]; ring
      _ = ∑ j, K * (medAt φ P j - medAt ψ P j) := by rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hcol j)
  linarith
end BudgetWelfare
namespace BudgetWelfare
namespace MP2
open Finset
theorem countP_range (k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (List.range k).countP (fun x => decide (p x)) = ((Finset.range k).filter p).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p k
    · simp [h]
    · simp [h]
theorem countP_ofFn (n : ℕ) (x : Fin n → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (List.ofFn x).countP (fun y => decide (p y)) = (univ.filter (fun i => p (x i))).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, Fin.card_filter_univ_succ]
    by_cases h : p (x 0)
    · simp [h]
    · simp [h]
noncomputable def medV {n : ℕ} (φ : ℕ → ℝ) (x : Fin n → ℝ) : ℝ :=
  med ((List.range (n + 1)).map φ ++ List.ofFn x)
theorem phantomMedian_eq {n m : ℕ} (f : ℕ → ℝ → ℝ) (P : Profile n m) (t : ℝ) (j : Fin m) :
    phantomMedian f P t j = medV (fun k => f k t) (fun i => vote P i j) := rfl
theorem len_list {n : ℕ} (φ : ℕ → ℝ) (x : Fin n → ℝ) :
    ((List.range (n + 1)).map φ ++ List.ofFn x).length = 2 * n + 1 := by
  simp; ring
theorem medV_le_iff {n : ℕ} (φ : ℕ → ℝ) (x : Fin n → ℝ) (v : ℝ) :
    medV φ x ≤ v ↔ n + 1 ≤ ((range (n + 1)).filter (fun k => φ k ≤ v)).card +
      (univ.filter (fun i => x i ≤ v)).card := by
  unfold medV med
  rw [len_list]
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h2, sortedVals_getD_le_iff _ n (by rw [len_list]; omega), List.countP_append,
    List.countP_map]
  rw [show (fun y => decide (y ≤ v)) ∘ φ = fun k => decide (φ k ≤ v) from rfl,
    countP_range, countP_ofFn]
theorem lt_medV_iff {n : ℕ} (φ : ℕ → ℝ) (x : Fin n → ℝ) (v : ℝ) :
    v < medV φ x ↔ n + 1 ≤ ((range (n + 1)).filter (fun k => v < φ k)).card +
      (univ.filter (fun i => v < x i)).card := by
  unfold medV med
  rw [len_list]
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h2, lt_sortedVals_getD_iff _ n (by rw [len_list]; omega), List.countP_append,
    List.countP_map, len_list]
  rw [show (fun y => decide (v < y)) ∘ φ = fun k => decide (v < φ k) from rfl,
    countP_range, countP_ofFn]
  constructor <;> intro h <;> omega
theorem medV_congr {n : ℕ} {φ ψ : ℕ → ℝ} (h : ∀ k ≤ n, φ k = ψ k) (x : Fin n → ℝ) :
    medV φ x = medV ψ x := by
  unfold medV
  congr 2
  apply List.map_congr_left
  intro k hk
  exact h k (by simpa [Nat.lt_succ_iff] using hk)
theorem medV_mono {n : ℕ} {φ ψ : ℕ → ℝ} {x y : Fin n → ℝ} (hφ : ∀ k ≤ n, φ k ≤ ψ k)
    (hx : ∀ i, x i ≤ y i) : medV φ x ≤ medV ψ y := by
  have h := (medV_le_iff ψ y (medV ψ y)).1 le_rfl
  rw [medV_le_iff]
  refine le_trans h (add_le_add (card_le_card ?_) (card_le_card ?_))
  · intro k hk
    simp only [mem_filter, mem_range] at hk ⊢
    exact ⟨hk.1, le_trans (hφ k (by omega)) hk.2⟩
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact le_trans (hx i) hi
theorem medV_side {n : ℕ} (φ : ℕ → ℝ) {x y : Fin n → ℝ}
    (h : ∀ i, y i ≤ x i ∨ (medV φ x < x i ∧ x i ≤ y i)) : medV φ y ≤ medV φ x := by
  have h0 := (medV_le_iff φ x (medV φ x)).1 le_rfl
  rw [medV_le_iff]
  refine le_trans h0 (add_le_add le_rfl (card_le_card ?_))
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  rcases h i with h1 | h1
  · exact le_trans h1 hi
  · exact absurd hi (not_le.2 h1.1)
theorem medV_single {n : ℕ} (φ : ℕ → ℝ) (hanti : ∀ k k', k ≤ k' → k' ≤ n → φ k' ≤ φ k)
    (h01 : ∀ k ≤ n, 0 ≤ φ k ∧ φ k ≤ 1) (x : Fin n → ℝ) (S : Finset (Fin n))
    (hx : ∀ i, x i = if i ∈ S then 1 else 0) : medV φ x = φ (n - S.card) := by
  have hSc : S.card ≤ n := by simpa using card_le_univ S
  apply le_antisymm
  · rw [medV_le_iff]
    have h1 : (range (n + 1)).filter (fun k => n - S.card ≤ k) ⊆
        (range (n + 1)).filter (fun k => φ k ≤ φ (n - S.card)) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      exact ⟨hk.1, hanti _ _ hk.2 (by omega)⟩
    have h2 : Sᶜ ⊆ univ.filter (fun i => x i ≤ φ (n - S.card)) := by
      intro i hi
      simp only [mem_compl] at hi
      simp only [mem_filter, mem_univ, true_and, hx i, hi, if_false]
      exact (h01 _ (by omega)).1
    have h3 : ((range (n + 1)).filter (fun k => n - S.card ≤ k)).card = S.card + 1 := by
      have : (range (n + 1)).filter (fun k => n - S.card ≤ k) = Ico (n - S.card) (n + 1) := by
        ext k; simp [mem_Ico]; omega
      rw [this, Nat.card_Ico]; omega
    have h4 := card_le_card h1
    have h5 := card_le_card h2
    rw [card_compl, Fintype.card_fin] at h5
    omega
  · by_contra hlt
    push Not at hlt
    have := (medV_le_iff φ x (medV φ x)).1 le_rfl
    have h1 : (range (n + 1)).filter (fun k => φ k ≤ medV φ x) ⊆ Ioc (n - S.card) n := by
      intro k hk
      simp only [mem_filter, mem_range] at hk
      simp only [mem_Ioc]
      refine ⟨?_, by omega⟩
      by_contra hk2
      push Not at hk2
      have := hanti k (n - S.card) hk2 (by omega)
      linarith [hk.2]
    have h2 : univ.filter (fun i => x i ≤ medV φ x) ⊆ Sᶜ := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp only [mem_compl]
      intro hiS
      rw [hx i, if_pos hiS] at hi
      have := (h01 (n - S.card) (by omega)).2
      linarith
    have h4 := card_le_card h1
    have h5 := card_le_card h2
    rw [Nat.card_Ioc] at h4
    rw [card_compl, Fintype.card_fin] at h5
    omega
theorem ps_anti {n : ℕ} {f : ℕ → ℝ → ℝ} (hf : IsPhantomSystem n f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∀ k k', k ≤ k' → k' ≤ n → f k' t ≤ f k t := by
  intro k k' hkk' hk'
  induction k', hkk' using Nat.le_induction with
  | base => exact le_rfl
  | succ k' hk ih => exact le_trans (hf.2.2.2.2.2 k' (by omega) t ht) (ih (by omega))
theorem ps_01 {n : ℕ} {f : ℕ → ℝ → ℝ} (hf : IsPhantomSystem n f) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∀ k ≤ n, 0 ≤ f k t ∧ f k t ≤ 1 := by
  intro k hk
  exact hf.2.2.1 k hk ht
noncomputable def capF (F : ℕ → ℕ → ℝ → ℝ) (n k : ℕ) (t : ℝ) : ℝ :=
  min (F n k t) (((n : ℝ) - k) / n)
theorem cap_nonneg {n k : ℕ} (hk : k ≤ n) : 0 ≤ ((n : ℝ) - k) / n := by
  apply div_nonneg _ (Nat.cast_nonneg n)
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  linarith
theorem cap_le_one {n k : ℕ} : ((n : ℝ) - k) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [div_le_one (by exact_mod_cast h)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
theorem capF_system {n : ℕ} (hn : 1 ≤ n) {F : ℕ → ℕ → ℝ → ℝ} (hf : IsPhantomSystem n (F n)) :
    IsPhantomSystem n (capF F n) := by
  obtain ⟨hmono, hcont, hmaps, h0, h1, hord⟩ := hf
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk a ha b hb hab
    exact min_le_min (hmono k hk ha hb hab) le_rfl
  · intro k hk
    exact ContinuousOn.inf (hcont k hk) continuousOn_const
  · intro k hk t ht
    have := hmaps k hk ht
    exact ⟨le_min this.1 (cap_nonneg hk), le_trans (min_le_right _ _) cap_le_one⟩
  · intro k hk
    simp only [capF, h0 k hk]
    exact min_eq_left (cap_nonneg hk)
  · intro k hk
    simp only [capF]
    refine le_min (h1 k hk) (le_of_eq ?_)
    field_simp
  · intro k hk t ht
    simp only [capF]
    refine min_le_min (hord k hk t ht) ?_
    apply div_le_div_of_nonneg_right _ hnpos.le
    push_cast; linarith
noncomputable def smProf {n m : ℕ} (c : Fin n → Fin m) : Profile n m :=
  fun i => ⟨Pi.single (c i) 1, single_mem_stdSimplex ℝ (c i)⟩
theorem vote_smProf {n m : ℕ} (c : Fin n → Fin m) (i : Fin n) (j : Fin m) :
    vote (smProf c) i j = if i ∈ univ.filter (fun i => c i = j) then 1 else 0 := by
  simp only [vote, smProf, mem_filter, mem_univ, true_and, Pi.single_apply]
  by_cases h : c i = j
  · simp [h]
  · simp [h, Ne.symm h]
theorem smProf_single {n m : ℕ} (c : Fin n → Fin m) : IsSingleMinded (smProf c) := by
  intro i
  refine ⟨c i, ?_⟩
  rw [vote_smProf]; simp
theorem sum_vote_smProf {n m : ℕ} (c : Fin n → Fin m) (j : Fin m) :
    ∑ i, vote (smProf c) i j = ((univ.filter (fun i => c i = j)).card : ℝ) := by
  simp_rw [vote_smProf]
  rw [Finset.sum_boole]; simp
theorem medV_smProf {n m : ℕ} (φ : ℕ → ℝ) (hanti : ∀ k k', k ≤ k' → k' ≤ n → φ k' ≤ φ k)
    (h01 : ∀ k ≤ n, 0 ≤ φ k ∧ φ k ≤ 1) (c : Fin n → Fin m) (j : Fin m) :
    medV φ (fun i => vote (smProf c) i j) = φ (n - (univ.filter (fun i => c i = j)).card) :=
  medV_single φ hanti h01 _ _ (fun i => vote_smProf c i j)
theorem obs4 {B : Mechanism} {F : ℕ → ℕ → ℝ → ℝ} (hF : IsPhantomFamily F) (hB : InducedBy B F)
    (hsm : SMProportional B) {n : ℕ} (hn : 1 ≤ n) {k : ℕ} {t : ℝ} (hk : k ≤ n)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hgt : ((n : ℝ) - k) / n < F n k t) :
    ∀ k', n - k ≤ k' → k' ≤ n → ((n : ℝ) - k') / n ≤ F n k' t := by
  intro k' hk'1 hk'2
  have hf := hF n hn
  set a := n - k with ha
  set b := (n - k) + (n - k') with hb
  let c : Fin n → Fin 3 := fun i => if i.val < a then 0 else if i.val < b then 1 else 2
  have hc0 : (univ.filter (fun i => c i = 0)).card = a := by
    have : univ.filter (fun i => c i = 0) = univ.filter (fun i : Fin n => i.val < a) := by
      ext i; simp only [mem_filter, mem_univ, true_and, c]
      split_ifs <;> simp_all
    rw [this, Fin.card_filter_val_lt]; omega
  have hc1 : (univ.filter (fun i => c i = 1)).card = n - k' := by
    have : univ.filter (fun i => c i = 1) = univ.filter (fun i : Fin n => i.val < b) \
        univ.filter (fun i : Fin n => i.val < a) := by
      ext i; simp only [mem_filter, mem_univ, true_and, c, mem_sdiff]
      split_ifs <;> simp_all
    rw [this, card_sdiff_of_subset, Fin.card_filter_val_lt, Fin.card_filter_val_lt]
    · omega
    · intro i; simp only [mem_filter, mem_univ, true_and]; omega
  obtain ⟨t', ht', hBeq⟩ := hB n 3 hn (by norm_num) (smProf c)
  have hsmeq := hsm n 3 hn (by norm_num) (smProf c) (smProf_single c)
  have key : ∀ j : Fin 3, F n (n - (univ.filter (fun i => c i = j)).card) t' =
      (1 / (n : ℝ)) * ((univ.filter (fun i => c i = j)).card : ℝ) := by
    intro j
    have e1 := congrFun hBeq j
    have e2 := congrFun hsmeq j
    rw [e2, phantomMedian_eq, medV_smProf _ (ps_anti hf ht'.1) (ps_01 hf ht'.1),
      sum_vote_smProf] at e1
    exact e1.symm
  have k0 := key 0
  have k1 := key 1
  rw [hc0] at k0
  rw [hc1] at k1
  have e0 : n - a = k := by omega
  have e1 : n - (n - k') = k' := by omega
  rw [e0] at k0
  rw [e1] at k1
  have hkr : ((a : ℕ) : ℝ) = (n : ℝ) - k := by rw [ha]; push_cast [hk]; ring
  have hk'r : ((n - k' : ℕ) : ℝ) = (n : ℝ) - k' := by push_cast [hk'2]; ring
  rw [hkr] at k0
  rw [hk'r] at k1
  have hlt : t' < t := by
    by_contra hle
    push Not at hle
    have := hf.1 k hk ht ht'.1 hle
    rw [k0] at this
    have : ((n : ℝ) - k) / n = 1 / n * ((n : ℝ) - k) := by ring
    linarith
  have := hf.1 k' hk'2 ht'.1 ht hlt.le
  rw [k1] at this
  have e3 : ((n : ℝ) - k') / n = 1 / n * ((n : ℝ) - k') := by ring
  linarith
theorem claim {B : Mechanism} {F : ℕ → ℕ → ℝ → ℝ} (hF : IsPhantomFamily F) (hB : InducedBy B F)
    (hsm : SMProportional B) {n m : ℕ} (hn : 1 ≤ n) (P : Profile n m) {t : ℝ}
    (ht : IsNormalizationTime (F n) P t) :
    ∑ j, phantomMedian (capF F n) P t j = 1 := by
  classical
  have hf := hF n hn
  have hg := capF_system hn hf
  have ht01 := ht.1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set f := F n with hfdef
  let g : ℕ → ℝ := fun k => capF F n k t
  have hgf : ∀ k, g k ≤ f k t := fun k => min_le_left _ _
  let A : ℕ → ℕ → ℝ := fun s k => if k < s then f k t else g k
  let col : Fin m → Fin n → ℝ := fun j i => vote P i j
  let S : ℕ → ℝ := fun s => ∑ j, medV (A s) (col j)
  have hAmono : ∀ s s', s ≤ s' → ∀ k, A s k ≤ A s' k := by
    intro s s' hss' k
    simp only [A]
    split_ifs <;> first | exact le_rfl | exact hgf k | omega
  have hSmono : ∀ s s', s ≤ s' → S s ≤ S s' := by
    intro s s' hss'
    exact Finset.sum_le_sum fun j _ => medV_mono (fun k _ => hAmono s s' hss' k) (fun _ => le_rfl)
  have hSn : S (n + 1) = 1 := by
    rw [← ht.2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [phantomMedian_eq]
    exact medV_congr (fun k hk => by simp only [A]; rw [if_pos (by omega)]) _
  have hS0 : S 0 = ∑ j, phantomMedian (capF F n) P t j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [phantomMedian_eq]
    exact medV_congr (fun k hk => by simp only [A]; rw [if_neg (by omega)]) _
  rw [← hS0]
  refine le_antisymm (hSn ▸ hSmono 0 (n + 1) (by omega)) ?_
  by_contra hS0lt
  push Not at hS0lt
  have hex : ∃ s, 1 ≤ S s := ⟨n + 1, hSn.ge⟩
  set s0 := Nat.find hex with hs0
  have hs0spec : 1 ≤ S s0 := Nat.find_spec hex
  have hs0le : s0 ≤ n + 1 := Nat.find_min' hex hSn.ge
  have hs0pos : s0 ≠ 0 := by
    intro h; rw [h] at hs0spec; linarith
  set ks := s0 - 1 with hks
  have hksS : S ks < 1 := by
    have := Nat.find_min hex (show ks < s0 by omega)
    push Not at this; exact this
  have hks1 : ks + 1 = s0 := by omega
  have hksn : ks ≤ n := by omega
  have hSks1 : S (ks + 1) = 1 := by
    rw [hks1]; exact le_antisymm (hSn ▸ hSmono _ _ hs0le) hs0spec
  obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset (Fin m)),
      medV (A ks) (col j) < medV (A (ks + 1)) (col j) := by
    apply Finset.exists_lt_of_sum_lt
    show S ks < S (ks + 1)
    linarith
  set x := col j with hx
  have hAeq : ∀ k, k ≠ ks → A (ks + 1) k = A ks k := by
    intro k hk; simp only [A]
    by_cases h : k < ks
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  have hAk1 : A (ks + 1) ks = f ks t := by simp [A]
  have hAk0 : A ks ks = g ks := by simp [A]
  set fk := f ks t with hfk
  set gk := g ks with hgk
  have hgk_lt : gk < fk := by
    rcases (hgf ks).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ∀ k ≤ n, A ks k = A (ks + 1) k := by
        intro k _
        by_cases hk : k = ks
        · rw [hk, hAk0, hAk1]; exact h
        · exact (hAeq k hk).symm
      rw [medV_congr this] at hj
      exact lt_irrefl _ hj
  have hgk_eq : gk = ((n : ℝ) - ks) / n := by
    have : gk = min fk (((n : ℝ) - ks) / n) := rfl
    rcases min_choice fk (((n : ℝ) - ks) / n) with h | h
    · rw [this, h] at hgk_lt; exact absurd hgk_lt (lt_irrefl _)
    · rw [this, h]
  have hcap : ((n : ℝ) - ks) / n < f ks t := hgk_eq ▸ hgk_lt
  have hO := obs4 hF hB hsm hn hksn ht01 hcap
  set lo := medV (A ks) x with hlo
  set hi := medV (A (ks + 1)) x with hhi
  have hlo_fk : lo < fk := by
    by_contra hle; push Not at hle
    have : hi ≤ lo := by
      rw [hhi, medV_le_iff]
      refine le_trans ((medV_le_iff _ x lo).1 le_rfl) (add_le_add (card_le_card ?_) le_rfl)
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      refine ⟨hk.1, ?_⟩
      by_cases hkk : k = ks
      · rw [hkk, hAk1]; exact hle
      · rw [hAeq k hkk]; exact hk.2
    linarith
  have hgk_hi : gk < hi := by
    by_contra hle; push Not at hle
    have : lo < lo := by
      rw [hlo, lt_medV_iff]
      refine le_trans ((lt_medV_iff _ x lo).1 hj) (add_le_add (card_le_card ?_) le_rfl)
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      refine ⟨hk.1, ?_⟩
      by_cases hkk : k = ks
      · rw [hkk, hAk0]; linarith
      · rw [← hAeq k hkk]; exact hk.2
    exact lt_irrefl _ this
  have hLU : max lo gk < min hi fk :=
    max_lt (lt_min hj hlo_fk) (lt_min hgk_hi hgk_lt)
  let W : Finset ℝ := (univ.image x) ∪ ((range (n + 1)).image (A (ks + 1))) ∪
    ((range (n + 1)).image (A ks))
  obtain ⟨τ, hτI, hτW⟩ := (Set.Ioo_infinite hLU).exists_notMem_finset W
  have hτlo : lo < τ := lt_of_le_of_lt (le_max_left _ _) hτI.1
  have hτgk : gk < τ := lt_of_le_of_lt (le_max_right _ _) hτI.1
  have hτhi : τ < hi := lt_of_lt_of_le hτI.2 (min_le_left _ _)
  have hτfk : τ < fk := lt_of_lt_of_le hτI.2 (min_le_right _ _)
  have hxτ : ∀ i, x i ≠ τ := by
    intro i h; apply hτW; simp only [W, mem_union, mem_image, mem_univ, true_and]
    exact Or.inl (Or.inl ⟨i, h⟩)
  let H : ℕ → ℝ := fun k => if k = ks then τ else A (ks + 1) k
  have hHA : ∀ k, H k ≤ A (ks + 1) k := by
    intro k; simp only [H]; split_ifs with h
    · rw [h, hAk1]; exact hτfk.le
    · exact le_rfl
  have hmedH : medV H x = τ := by
    apply le_antisymm
    · rw [medV_le_iff]
      refine le_trans ((medV_le_iff _ x τ).1 (hlo ▸ hτlo.le)) (add_le_add (card_le_card ?_) le_rfl)
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      refine ⟨hk.1, ?_⟩
      simp only [H]; split_ifs with hkk
      · exact le_rfl
      · rw [hAeq k hkk]; exact hk.2
    · by_contra hlt; push Not at hlt
      have : medV H x < medV H x := by
        rw [lt_medV_iff]
        refine le_trans ((lt_medV_iff _ x _).1 (lt_trans hlt hτhi)) (add_le_add (card_le_card ?_) le_rfl)
        intro k hk
        simp only [mem_filter, mem_range] at hk ⊢
        refine ⟨hk.1, ?_⟩
        simp only [H]; split_ifs with hkk
        · exact hlt
        · exact hk.2
      exact lt_irrefl _ this
  have hsumH : ∑ j', medV H (col j') < 1 := by
    rw [← hSks1]
    apply Finset.sum_lt_sum
    · intro j' _; exact medV_mono (fun k _ => hHA k) (fun _ => le_rfl)
    · exact ⟨j, mem_univ _, by rw [← hx, hmedH]; exact hτhi⟩
  have hfanti := ps_anti hf ht01
  have hganti := ps_anti hg ht01
  have hf01 := ps_01 hf ht01
  have hg01 := ps_01 hg ht01
  have hHlt : ∀ k, k < ks → H k = f k t := by
    intro k hk; simp only [H, A]; rw [if_neg (by omega), if_pos (by omega)]
  have hHgt : ∀ k, ks < k → H k = g k := by
    intro k hk; simp only [H, A]; rw [if_neg (by omega), if_neg (by omega)]
  have hHks : H ks = τ := by simp [H]
  have hHanti : ∀ k k', k ≤ k' → k' ≤ n → H k' ≤ H k := by
    intro k k' hkk' hk'
    rcases lt_trichotomy k ks with h1 | h1 | h1 <;> rcases lt_trichotomy k' ks with h2 | h2 | h2
    · rw [hHlt k h1, hHlt k' h2]; exact hfanti k k' hkk' hk'
    · rw [hHlt k h1, h2, hHks]; exact le_trans hτfk.le (hfanti k ks (by omega) hksn)
    · rw [hHlt k h1, hHgt k' h2]
      exact le_trans (hgf k') (hfanti k k' hkk' hk')
    · omega
    · rw [h1, h2]
    · rw [h1, hHks, hHgt k' h2]
      exact le_trans (hganti ks k' h2.le hk') hτgk.le
    · omega
    · omega
    · rw [hHgt k h1, hHgt k' h2]; exact hganti k k' hkk' hk'
  have hH01 : ∀ k ≤ n, 0 ≤ H k ∧ H k ≤ 1 := by
    intro k hk
    rcases lt_trichotomy k ks with h1 | h1 | h1
    · rw [hHlt k h1]; exact hf01 k hk
    · rw [h1, hHks]
      exact ⟨le_trans (hg01 ks hksn).1 hτgk.le, le_trans hτfk.le (hf01 ks hksn).2⟩
    · rw [hHgt k h1]; exact hg01 k hk
  set sv := (univ.filter (fun i => τ < x i)).card with hsv
  have hsv_le : sv ≤ n - ks := by
    have hn1 : ¬ (τ < medV H x) := by rw [hmedH]; exact lt_irrefl _
    rw [lt_medV_iff] at hn1
    have : ks ≤ ((range (n + 1)).filter (fun k => τ < H k)).card := by
      have hsub : range ks ⊆ (range (n + 1)).filter (fun k => τ < H k) := by
        intro k hk
        simp only [mem_range] at hk
        simp only [mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        rw [hHlt k hk]; exact lt_of_lt_of_le hτfk (hfanti k ks hk.le hksn)
      simpa using card_le_card hsub
    omega
  have hsv_ge : n - ks ≤ sv := by
    let T := W.filter (· < τ)
    obtain ⟨w, hwτ, hwT⟩ : ∃ w, w < τ ∧ ∀ y ∈ T, y ≤ w := by
      by_cases hT : T.Nonempty
      · refine ⟨T.max' hT, ?_, fun y hy => T.le_max' y hy⟩
        have := T.max'_mem hT
        simp only [T, mem_filter] at this
        exact this.2
      · refine ⟨τ - 1, by linarith, fun y hy => absurd ⟨y, hy⟩ hT⟩
    have hcnt := (lt_medV_iff H x w).1 (by rw [hmedH]; exact hwτ)
    have h1 : (range (n + 1)).filter (fun k => w < H k) ⊆ range (ks + 1) := by
      intro k hk
      simp only [mem_filter, mem_range] at hk ⊢
      by_contra hk2
      have hkgt : ks < k := by omega
      have hle : H k ≤ w := by
        apply hwT
        simp only [T, W, mem_filter, mem_union, mem_image, mem_range]
        refine ⟨Or.inl (Or.inr ⟨k, hk.1, ?_⟩), ?_⟩
        · simp only [H]; rw [if_neg (by omega)]
        · rw [hHgt k hkgt]; exact lt_of_le_of_lt (hganti ks k hkgt.le (by omega)) hτgk
      linarith [hk.2]
    have h2 : univ.filter (fun i => w < x i) ⊆ univ.filter (fun i => τ < x i) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_contra hni; push Not at hni
      have hlt : x i < τ := lt_of_le_of_ne hni (hxτ i)
      have : x i ≤ w := by
        apply hwT
        simp only [T, W, mem_filter, mem_union, mem_image, mem_univ, true_and]
        exact ⟨Or.inl (Or.inl ⟨i, rfl⟩), hlt⟩
      linarith
    have := card_le_card h1
    have := card_le_card h2
    simp only [card_range] at *
    omega
  have hsv : sv = n - ks := le_antisymm hsv_le hsv_ge
  have pick : ∀ i, ∃ j', medV H (col j') < vote P i j' := by
    intro i
    obtain ⟨j', _, hj'⟩ := Finset.exists_lt_of_sum_lt (s := univ)
      (f := fun j' => medV H (col j')) (g := fun j' => vote P i j')
      (by rw [sum_vote]; exact hsumH)
    exact ⟨j', hj'⟩
  let c : Fin n → Fin m := fun i => if τ < x i then j else Classical.choose (pick i)
  have hcspec : ∀ i, medV H (col (c i)) < vote P i (c i) := by
    intro i; simp only [c]; split_ifs with h
    · rw [← hx, hmedH]; exact h
    · exact Classical.choose_spec (pick i)
  have hcj : univ.filter (fun i => c i = j) = univ.filter (fun i => τ < x i) := by
    ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h
      have := hcspec i
      rw [h, ← hx, hmedH] at this
      exact this
    · intro h; simp only [c, if_pos h]
  set Q := smProf c with hQ
  have hQle : ∀ j', medV H (fun i => vote Q i j') ≤ medV H (col j') := by
    intro j'
    apply medV_side
    intro i
    rw [vote_smProf]
    simp only [mem_filter, mem_univ, true_and]
    split_ifs with h
    · right
      refine ⟨?_, vote_le_one P i j'⟩
      have := hcspec i; rw [h] at this; exact this
    · left; exact vote_nonneg P i j'
  have hQsum : ∑ j', medV H (fun i => vote Q i j') < 1 :=
    lt_of_le_of_lt (Finset.sum_le_sum fun j' _ => hQle j') hsumH
  set cnt : Fin m → ℕ := fun j' => (univ.filter (fun i => c i = j')).card with hcnt
  have hcntsum : ∑ j', cnt j' = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)
    simpa using this.symm
  have hcntj : cnt j = n - ks := by simp only [cnt]; rw [hcj, ← hsv]
  have hcnt_le : ∀ j', j' ≠ j → cnt j' ≤ ks := by
    intro j' hj'
    have : cnt j + cnt j' ≤ ∑ j'', cnt j'' := by
      have := Finset.sum_le_sum_of_subset (f := cnt) (subset_univ ({j, j'} : Finset (Fin m)))
      rwa [Finset.sum_pair (Ne.symm hj')] at this
    omega
  have hcnt_n : ∀ j', cnt j' ≤ n := by
    intro j'; have := card_le_univ (univ.filter (fun i => c i = j')); simpa using this
  have hmedQ : ∀ j', medV H (fun i => vote Q i j') = H (n - cnt j') := by
    intro j'; exact medV_smProf H hHanti hH01 c j'
  have hHge : ∀ idx, n - ks ≤ idx → idx ≤ n → ((n : ℝ) - idx) / n ≤ H idx := by
    intro idx h1 h2
    rcases lt_trichotomy idx ks with h | h | h
    · rw [hHlt idx h]; exact hO idx h1 h2
    · rw [h, hHks, ← hgk_eq]; exact hτgk.le
    · rw [hHgt idx h]
      show ((n : ℝ) - idx) / n ≤ min (F n idx t) (((n : ℝ) - idx) / n)
      exact le_min (hO idx h1 h2) le_rfl
  have hcast : ∀ j', ((n : ℝ) - ((n - cnt j' : ℕ) : ℝ)) / n = (cnt j' : ℝ) / n := by
    intro j'; rw [Nat.cast_sub (hcnt_n j')]; ring
  have hlow : ∑ j', (cnt j' : ℝ) / n < ∑ j', medV H (fun i => vote Q i j') := by
    apply Finset.sum_lt_sum
    · intro j' _
      rw [hmedQ, ← hcast]
      by_cases hj' : j' = j
      · rw [hj', hcntj, show n - (n - ks) = ks by omega, hHks, ← hgk_eq]
        exact hτgk.le
      · exact hHge _ (by have := hcnt_le j' hj'; omega) (by omega)
    · refine ⟨j, mem_univ _, ?_⟩
      rw [hmedQ, ← hcast, hcntj, show n - (n - ks) = ks by omega, hHks, ← hgk_eq]
      exact hτgk
  have : ∑ j', (cnt j' : ℝ) / n = 1 := by
    rw [← Finset.sum_div]; rw [show (∑ j', (cnt j' : ℝ)) = (n : ℝ) by exact_mod_cast hcntsum]
    exact div_self hnpos.ne'
  linarith
end MP2
open MP2 Finset in
theorem lemma5_cap {B : Mechanism} {F : ℕ → ℕ → ℝ → ℝ} (hF : IsPhantomFamily F)
    (hB : InducedBy B F) (hsm : SMProportional B) :
    ∃ G : ℕ → ℕ → ℝ → ℝ, IsPhantomFamily G ∧ InducedBy B G ∧
      ∀ n, 1 ≤ n → ∀ k ≤ n, ∀ t ∈ Set.Icc (0 : ℝ) 1, G n k t ≤ ((n : ℝ) - k) / n := by
  refine ⟨capF F, fun n hn => capF_system hn (hF n hn), ?_, ?_⟩
  · intro n m hn hm P
    obtain ⟨t, ht, hBP⟩ := hB n m hn hm P
    have hc := claim hF hB hsm hn P ht
    refine ⟨t, ⟨ht.1, hc⟩, ?_⟩
    rw [hBP]
    have hle : ∀ j ∈ (univ : Finset (Fin m)),
        phantomMedian (capF F n) P t j ≤ phantomMedian (F n) P t j := by
      intro j _
      rw [phantomMedian_eq, phantomMedian_eq]
      exact medV_mono (fun k _ => min_le_left _ _) (fun _ => le_rfl)
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (by rw [hc, ht.2])
    funext j
    exact (heq j (mem_univ _)).symm
  · intro n _ k _ t _
    exact min_le_right _ _
end BudgetWelfare
namespace BudgetWelfare.MP3
open BudgetWelfare Set
theorem thr_of (n : ℕ) (φ ψ : ℕ → ℝ)
    (h : ∀ k ≤ n, φ k < ψ k → ∀ k', k < k' → k' ≤ n → φ k' ≤ ψ k') :
    ∃ s ≤ n + 1, (∀ k < s, ψ k ≤ φ k) ∧ (∀ k, s ≤ k → k ≤ n → φ k ≤ ψ k) := by
  by_cases hall : ∀ k ≤ n, ψ k ≤ φ k
  · exact ⟨n + 1, le_rfl, fun k hk => hall k (by omega), fun k hk hk' => by omega⟩
  · have hex : ∃ k, k ≤ n ∧ φ k < ψ k := by
      push Not at hall
      obtain ⟨k, hk, hlt⟩ := hall
      exact ⟨k, hk, hlt⟩
    have hspec := Nat.find_spec hex
    refine ⟨Nat.find hex, by omega, fun k hk => ?_, fun k hk hkn => ?_⟩
    · have hmin := Nat.find_min hex hk
      have hkn : k ≤ n := by omega
      by_contra hc
      exact hmin ⟨hkn, lt_of_not_ge hc⟩
    · rcases eq_or_lt_of_le hk with heq | hlt
      · rw [← heq]; exact hspec.2.le
      · exact h _ hspec.1 hspec.2 k hlt hkn
theorem ps_antitone {n : ℕ} {f : ℕ → ℝ → ℝ} (hf : IsPhantomSystem n f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {k k' : ℕ} (hkk' : k ≤ k') (hk' : k' ≤ n) : f k' t ≤ f k t := by
  induction k' with
  | zero =>
    have : k = 0 := by omega
    subst this; exact le_rfl
  | succ k' ih =>
    rcases eq_or_lt_of_le hkk' with heq | hlt
    · rw [heq]
    · have h1 := hf.2.2.2.2.2 k' (by omega) t ht
      exact h1.trans (ih (by omega) (by omega))
theorem induced_movingPhantom {F : ℕ → ℕ → ℝ → ℝ} (hF : IsPhantomFamily F) :
    InducedBy (movingPhantom F) F :=
  fun _ _ hn hm P => movingPhantom_isMPOutput hn hm F (hF _ hn) P
theorem dom_of_thr (A B : Mechanism) (FA FB : ℕ → ℕ → ℝ → ℝ) (hFA : IsPhantomFamily FA)
    (hFB : IsPhantomFamily FB) (hA : InducedBy A FA) (hB : InducedBy B FB)
    (hthr : ∀ n, 1 ≤ n → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      ∀ k ≤ n, FA n k t < FB n k t' → ∀ k', k < k' → k' ≤ n → FA n k' t ≤ FB n k' t') :
    WelfareDominates A B := by
  intro n m hn hm P
  obtain ⟨t, ⟨ht, htn⟩, hAe⟩ := hA n m hn hm P
  obtain ⟨t', ⟨ht', htn'⟩, hBe⟩ := hB n m hn hm P
  have hsA := hFA n hn
  have hsB := hFB n hn
  obtain ⟨s, hs, hlo, hhi⟩ :=
    thr_of n (fun k => FA n k t) (fun k => FB n k t') (hthr n hn t ht t' ht')
  rw [hAe, hBe]
  exact lemma4_welfare_le hn P (fun k => FA n k t) (fun k => FB n k t')
    (fun k hk => hsA.2.2.2.2.2 k hk t ht) (fun k hk => hsB.2.2.2.2.2 k hk t' ht')
    (fun k hk => hsA.2.2.1 k hk ht) (fun k hk => hsB.2.2.1 k hk ht') htn htn' s hs hlo hhi
theorem div_le_one' {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ n) : ((n : ℝ) - k) / n ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_one hn']
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith
theorem div_nonneg' {n : ℕ} {k : ℕ} (hk : k ≤ n) : 0 ≤ ((n : ℝ) - k) / n := by
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  apply div_nonneg <;> linarith
theorem one_sub_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 - (k : ℝ) / n = ((n : ℝ) - k) / n := by
  have hn' : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  field_simp
theorem kdiv_nonneg (n k : ℕ) : 0 ≤ (k : ℝ) / n := by positivity
theorem ps_constant (n : ℕ) (hn : 1 ≤ n) : IsPhantomSystem n (constantFamily n) := by
  refine ⟨fun k _ => ?_, fun k _ => ?_, fun k _ => ?_, fun k _ => ?_, fun k _ => ?_,
    fun k _ t _ => ?_⟩
  · intro x _ y _ h; simpa [constantFamily] using h
  · exact continuous_id.continuousOn
  · intro x hx; simpa [constantFamily] using hx
  · simp [constantFamily]
  · simp only [constantFamily]; have := kdiv_nonneg n k; linarith
  · simp [constantFamily]
theorem ps_greedyMax (n : ℕ) (hn : 1 ≤ n) : IsPhantomSystem n (greedyMaxFamily n) := by
  refine ⟨fun k hk => ?_, fun k _ => ?_, fun k hk => ?_, fun k _ => ?_, fun k hk => ?_,
    fun k hk t ht => ?_⟩
  · have hc : (0 : ℝ) ≤ min 1 ((n : ℝ) - k) := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      exact le_min zero_le_one (by linarith)
    intro x _ y _ h
    simp only [greedyMaxFamily]
    exact mul_le_mul_of_nonneg_right h hc
  · exact (continuous_id.mul continuous_const).continuousOn
  · have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hc0 : (0 : ℝ) ≤ min 1 ((n : ℝ) - k) := le_min zero_le_one (by linarith)
    have hc1 : min 1 ((n : ℝ) - k) ≤ 1 := min_le_left _ _
    intro x hx
    simp only [greedyMaxFamily]
    exact ⟨mul_nonneg hx.1 hc0, by nlinarith [hx.1, hx.2]⟩
  · simp [greedyMaxFamily]
  · simp only [greedyMaxFamily, one_mul]
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_min ?_ ?_
    · have := kdiv_nonneg n k; linarith
    · rw [one_sub_eq hn]
      exact div_le_self (by linarith) hn'
  · simp only [greedyMaxFamily]
    push_cast
    exact mul_le_mul_of_nonneg_left (min_le_min_left _ (by linarith)) ht.1
theorem ps_fan (n : ℕ) (hn : 1 ≤ n) : IsPhantomSystem n (fanFamily n) := by
  refine ⟨fun k hk => ?_, fun k _ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk t ht => ?_⟩
  · intro x _ y _ h
    simp only [fanFamily]
    exact min_le_min_left _ h
  · exact (continuous_const.min continuous_id).continuousOn
  · intro x hx
    simp only [fanFamily]
    exact ⟨le_min (div_nonneg' hk) hx.1, min_le_of_right_le hx.2⟩
  · simp only [fanFamily]; exact min_eq_right (div_nonneg' hk)
  · simp only [fanFamily]; rw [min_eq_left (div_le_one' hn hk), one_sub_eq hn]
  · simp only [fanFamily]
    push_cast
    refine min_le_min_right _ ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
theorem ps_independentMarkets (n : ℕ) (hn : 1 ≤ n) :
    IsPhantomSystem n (independentMarketsFamily n) := by
  refine ⟨fun k hk => ?_, fun k _ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk t ht => ?_⟩
  · intro x _ y _ h
    simp only [independentMarketsFamily]
    exact mul_le_mul_of_nonneg_right h (div_nonneg' hk)
  · exact (continuous_id.mul continuous_const).continuousOn
  · intro x hx
    simp only [independentMarketsFamily]
    have h1 := div_le_one' hn hk
    have h0 := div_nonneg' hk
    exact ⟨mul_nonneg hx.1 h0, by nlinarith [hx.1, hx.2]⟩
  · simp [independentMarketsFamily]
  · simp only [independentMarketsFamily, one_mul]; rw [one_sub_eq hn]
  · simp only [independentMarketsFamily]
    push_cast
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hn'.le) ht.1
theorem ps_ladder (n : ℕ) (hn : 1 ≤ n) : IsPhantomSystem n (ladderFamily n) := by
  refine ⟨fun k hk => ?_, fun k _ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk t ht => ?_⟩
  · intro x _ y _ h
    simp only [ladderFamily]
    exact max_le_max (by linarith) le_rfl
  · exact ((continuous_id.sub continuous_const).max continuous_const).continuousOn
  · intro x hx
    simp only [ladderFamily]
    have := kdiv_nonneg n k
    exact ⟨le_max_right _ _, max_le (by linarith [hx.2]) zero_le_one⟩
  · simp only [ladderFamily]
    have := kdiv_nonneg n k
    exact max_eq_right (by linarith)
  · simp only [ladderFamily]; exact le_max_left _ _
  · simp only [ladderFamily]
    push_cast
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine max_le_max ?_ le_rfl
    have : (k : ℝ) / n ≤ ((k : ℝ) + 1) / n := div_le_div_of_nonneg_right (by linarith) hn'.le
    linarith
theorem ps_util (n : ℕ) (hn : 1 ≤ n) : IsPhantomSystem n (utilFamily n) := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  refine ⟨fun k hk => ?_, fun k _ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk t ht => ?_⟩
  · intro x _ y _ h
    simp only [utilFamily]
    exact max_le_max le_rfl (min_le_min le_rfl (by nlinarith))
  · exact (continuous_const.max (continuous_const.min
      ((continuous_id.mul continuous_const).sub continuous_const))).continuousOn
  · intro x hx
    simp only [utilFamily]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · simp only [utilFamily, zero_mul, zero_sub]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact max_eq_left (min_le_of_right_le (by linarith))
  · simp only [utilFamily, one_mul]
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have := kdiv_nonneg n k
    exact le_max_of_le_right (le_min (by linarith) (by linarith))
  · simp only [utilFamily]
    push_cast
    exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
theorem ps_utilProp (n : ℕ) (hn : 1 ≤ n) : IsPhantomSystem n (utilPropFamily n) := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  refine ⟨fun k hk => ?_, fun k _ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk t ht => ?_⟩
  · intro x _ y _ h
    simp only [utilPropFamily]
    exact max_le_max le_rfl (min_le_min le_rfl (by nlinarith))
  · exact (continuous_const.max (continuous_const.min
      ((continuous_id.mul continuous_const).sub continuous_const))).continuousOn
  · intro x hx
    simp only [utilPropFamily]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_of_left_le (div_le_one' hn hk))⟩
  · simp only [utilPropFamily, zero_mul, zero_sub]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact max_eq_left (min_le_of_right_le (by linarith))
  · simp only [utilPropFamily, one_mul]
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have := kdiv_nonneg n k
    refine le_max_of_le_right (le_min (by rw [one_sub_eq hn]) (by linarith))
  · simp only [utilPropFamily]
    push_cast
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine max_le_max le_rfl (min_le_min ?_ (by linarith))
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
noncomputable def puG (c t : ℝ) : ℝ :=
  if t < 1 / 2 then (if c ≤ 1 / 2 then 2 * t * (1 - 2 * c) else 0)
  else (if c ≤ 1 / 2 then (1 - c) * (3 - 2 * t) - 2 + 2 * t else (1 - c) * (2 * t - 1))
theorem pu_eq (n k : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    piecewiseUniformFamily n k t = puG ((k : ℝ) / n) t := by
  have hn' : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  unfold piecewiseUniformFamily puG
  split_ifs <;> field_simp <;> ring
theorem puG_mono (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : MonotoneOn (puG c) (Icc 0 1) := by
  intro s hs t ht hst
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  unfold puG
  split_ifs <;> nlinarith [mul_nonneg (sub_nonneg.2 hst) hc0, mul_nonneg hc0 hs0]
theorem puG_cont (c : ℝ) : Continuous (puG c) := by
  by_cases hc : c ≤ 1 / 2
  · have : puG c = fun t => if 1 / 2 ≤ t then (1 - c) * (3 - 2 * t) - 2 + 2 * t
        else 2 * t * (1 - 2 * c) := by
      funext t; unfold puG; simp only [hc, if_true]
      by_cases ht : t < 1 / 2
      · rw [if_pos ht, if_neg (not_le.2 ht)]
      · rw [if_neg ht, if_pos (not_lt.1 ht)]
    rw [this]
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
    intro x hx
    have hx' : x = 1 / 2 := by change (1 : ℝ) / 2 = x at hx; linarith
    rw [hx']; ring
  · have : puG c = fun t => if 1 / 2 ≤ t then (1 - c) * (2 * t - 1) else 0 := by
      funext t; unfold puG; simp only [hc, if_false]
      by_cases ht : t < 1 / 2
      · rw [if_pos ht, if_neg (not_le.2 ht)]
      · rw [if_neg ht, if_pos (not_lt.1 ht)]
    rw [this]
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id ?_
    intro x hx
    have hx' : x = 1 / 2 := by change (1 : ℝ) / 2 = x at hx; linarith
    rw [hx']; ring
theorem puG_maps (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    puG c t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨ht0, ht1⟩ := ht
  unfold puG
  split_ifs <;> constructor <;> nlinarith [mul_nonneg hc0 ht0, mul_nonneg hc0 (sub_nonneg.2 ht1)]
theorem puG_zero (c : ℝ) : puG c 0 = 0 := by
  unfold puG; norm_num
theorem puG_one (c : ℝ) : puG c 1 = 1 - c := by
  unfold puG; norm_num <;> split_ifs <;> ring
theorem puG_anti {c c' : ℝ} (hc0 : 0 ≤ c) (hcc' : c ≤ c') (hc'1 : c' ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : puG c' t ≤ puG c t := by
  obtain ⟨ht0, ht1⟩ := ht
  unfold puG
  split_ifs <;> nlinarith [mul_nonneg ht0 (sub_nonneg.2 hcc'), mul_nonneg (sub_nonneg.2 ht1) hc0,
    mul_nonneg (sub_nonneg.2 hc'1) ht0]
theorem puG_star {c c' : ℝ} (hc0 : 0 ≤ c) (hcc' : c ≤ c') (hc'1 : c' ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - c) * puG c' t ≤ (1 - c') * puG c t := by
  obtain ⟨ht0, ht1⟩ := ht
  unfold puG
  split_ifs with h1 h2 h3 h4 h5 h6 <;>
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 hcc'), mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hcc'),
      mul_nonneg (sub_nonneg.2 hc'1) ht0, mul_nonneg (mul_nonneg (sub_nonneg.2 hc'1) (sub_nonneg.2 ht1)) hc0,
      mul_nonneg (sub_nonneg.2 hc'1) (sub_nonneg.2 ht1)]
theorem ps_piecewiseUniform (n : ℕ) (hn : 1 ≤ n) :
    IsPhantomSystem n (piecewiseUniformFamily n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ∀ k ≤ n, (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨kdiv_nonneg n k, by rw [div_le_one hn']; exact_mod_cast hk⟩
  have hfun : ∀ k, piecewiseUniformFamily n k = puG ((k : ℝ) / n) := fun k => by
    funext t; exact pu_eq n k hn t
  refine ⟨fun k hk => ?_, fun k _ => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun k hk t ht => ?_⟩
  · rw [hfun]; exact puG_mono _ (hc k hk)
  · rw [hfun]; exact (puG_cont _).continuousOn
  · rw [hfun]; intro t ht; exact puG_maps _ (hc k hk) ht
  · rw [hfun]; exact puG_zero _
  · rw [hfun, puG_one]
  · rw [hfun, hfun]
    refine puG_anti (kdiv_nonneg n k) ?_ (hc (k + 1) (by omega)).2 ht
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
theorem pf_constant : IsPhantomFamily constantFamily := fun n hn => ps_constant n hn
theorem pf_greedyMax : IsPhantomFamily greedyMaxFamily := fun n hn => ps_greedyMax n hn
theorem pf_fan : IsPhantomFamily fanFamily := fun n hn => ps_fan n hn
theorem pf_independentMarkets : IsPhantomFamily independentMarketsFamily :=
  fun n hn => ps_independentMarkets n hn
theorem pf_ladder : IsPhantomFamily ladderFamily := fun n hn => ps_ladder n hn
theorem pf_util : IsPhantomFamily utilFamily := fun n hn => ps_util n hn
theorem pf_utilProp : IsPhantomFamily utilPropFamily := fun n hn => ps_utilProp n hn
theorem pf_piecewiseUniform : IsPhantomFamily piecewiseUniformFamily :=
  fun n hn => ps_piecewiseUniform n hn
theorem thr_star (n : ℕ) (φ : ℕ → ℝ) (d : ℝ)
    (hstar : ∀ k k', k ≤ k' → k' ≤ n → ((n : ℝ) - k) * φ k' ≤ ((n : ℝ) - k') * φ k) :
    ∀ k ≤ n, φ k < d * (((n : ℝ) - k) / n) → ∀ k', k < k' → k' ≤ n →
      φ k' ≤ d * (((n : ℝ) - k') / n) := by
  intro k _ hlt k' hkk' hk'
  have hkk'r : (k : ℝ) < k' := by exact_mod_cast hkk'
  have hk'r : (k' : ℝ) ≤ n := by exact_mod_cast hk'
  have hpos : (0 : ℝ) < (n : ℝ) - k := by linarith
  have h1 := hstar k k' hkk'.le hk'
  have h2 : ((n : ℝ) - k') * φ k ≤ ((n : ℝ) - k') * (d * (((n : ℝ) - k) / n)) :=
    mul_le_mul_of_nonneg_left hlt.le (by linarith)
  have h3 : ((n : ℝ) - k) * φ k' ≤ ((n : ℝ) - k) * (d * (((n : ℝ) - k') / n)) := by
    calc ((n : ℝ) - k) * φ k' ≤ ((n : ℝ) - k') * (d * (((n : ℝ) - k) / n)) := h1.trans h2
      _ = ((n : ℝ) - k) * (d * (((n : ℝ) - k') / n)) := by ring
  exact le_of_mul_le_mul_left h3 hpos
theorem nk_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : (n : ℝ) - k = n * (1 - (k : ℝ) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  field_simp
theorem pu_star {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ k k', k ≤ k' → k' ≤ n → ((n : ℝ) - k) * piecewiseUniformFamily n k' t ≤
      ((n : ℝ) - k') * piecewiseUniformFamily n k t := by
  intro k k' hkk' hk'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pu_eq n k' hn, pu_eq n k hn, nk_eq hn k, nk_eq hn k', mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (puG_star (kdiv_nonneg n k) ?_ ?_ ht) hn'.le
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hkk') hn'.le
  · rw [div_le_one hn']; exact_mod_cast hk'
theorem ladder_star {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∀ k k', k ≤ k' → k' ≤ n → ((n : ℝ) - k) * ladderFamily n k' t ≤
      ((n : ℝ) - k') * ladderFamily n k t := by
  intro k k' hkk' hk'
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [nk_eq hn k, nk_eq hn k', mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hn'.le
  simp only [ladderFamily]
  have hc0 := kdiv_nonneg n k
  have hcc' : (k : ℝ) / n ≤ (k' : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hkk') hn'.le
  have hc'1 : (k' : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hk'
  obtain ⟨ht0, ht1⟩ := ht
  have key : ∀ c c' : ℝ, 0 ≤ c → c ≤ c' → c' ≤ 1 →
      (1 - c) * max (t - c') 0 ≤ (1 - c') * max (t - c) 0 := by
    intro c c' hc0 hcc' hc'1
    rcases le_total (t - c') 0 with h | h
    · rw [max_eq_right h, mul_zero]
      exact mul_nonneg (by linarith) (le_max_right _ _)
    · rw [max_eq_left h, max_eq_left (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hcc') (sub_nonneg.2 ht1)]
  exact key _ _ hc0 hcc' hc'1
theorem im_eq (n k : ℕ) (t : ℝ) :
    independentMarketsFamily n k t = t * (((n : ℝ) - k) / n) := rfl
noncomputable def vP : Fin 4 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1 / 2, 1 / 2, 0]]
theorem vP_mem (i : Fin 4) : vP i ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [vP]
  · fin_cases i <;> simp [vP, Fin.sum_univ_succ] <;> norm_num
noncomputable def P1 : Profile 4 3 := fun i => ⟨vP i, vP_mem i⟩
noncomputable def vQ : Fin 4 → Fin 3 → ℝ :=
  ![![1 / 2, 1 / 2, 0], ![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]]
theorem vQ_mem (i : Fin 4) : vQ i ∈ stdSimplex ℝ (Fin 3) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [vQ]
  · fin_cases i <;> simp [vQ, Fin.sum_univ_succ] <;> norm_num
noncomputable def P2 : Profile 4 3 := fun i => ⟨vQ i, vQ_mem i⟩
theorem mp_eq {F : ℕ → ℕ → ℝ → ℝ} (hF : IsPhantomFamily F) {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (P : Profile n m) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hsum : ∑ j, phantomMedian (F n) P t j = 1) :
    movingPhantom F P = fun j => phantomMedian (F n) P t j :=
  mpOutput_unique (F n) (hF n hn) P (movingPhantom_isMPOutput hn hm F (hF n hn) P)
    ⟨t, ⟨ht, hsum⟩, rfl⟩
theorem l1_0 : phantomMedian (ladderFamily 4) P1 (11 / 12) 0 = 5 / 12 := by
  simp [phantomMedian, med, sortedVals, ladderFamily, vote, P1, vP, List.range_succ, List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem l1_1 : phantomMedian (ladderFamily 4) P1 (11 / 12) 1 = 5 / 12 := by
  simp [phantomMedian, med, sortedVals, ladderFamily, vote, P1, vP, List.range_succ, List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem l1_2 : phantomMedian (ladderFamily 4) P1 (11 / 12) 2 = 1 / 6 := by
  simp [phantomMedian, med, sortedVals, ladderFamily, vote, P1, vP, List.range_succ, List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem u1_0 : phantomMedian (piecewiseUniformFamily 4) P1 (9 / 10) 0 = 2 / 5 := by
  simp [phantomMedian, med, sortedVals, piecewiseUniformFamily, vote, P1, vP, List.range_succ,
    List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem u1_1 : phantomMedian (piecewiseUniformFamily 4) P1 (9 / 10) 1 = 2 / 5 := by
  simp [phantomMedian, med, sortedVals, piecewiseUniformFamily, vote, P1, vP, List.range_succ,
    List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem u1_2 : phantomMedian (piecewiseUniformFamily 4) P1 (9 / 10) 2 = 1 / 5 := by
  simp [phantomMedian, med, sortedVals, piecewiseUniformFamily, vote, P1, vP, List.range_succ,
    List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem l2_0 : phantomMedian (ladderFamily 4) P2 (2 / 3) 0 = 5 / 12 := by
  simp [phantomMedian, med, sortedVals, ladderFamily, vote, P2, vQ, List.range_succ, List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem l2_1 : phantomMedian (ladderFamily 4) P2 (2 / 3) 1 = 5 / 12 := by
  simp [phantomMedian, med, sortedVals, ladderFamily, vote, P2, vQ, List.range_succ, List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem l2_2 : phantomMedian (ladderFamily 4) P2 (2 / 3) 2 = 1 / 6 := by
  simp [phantomMedian, med, sortedVals, ladderFamily, vote, P2, vQ, List.range_succ, List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem u2_0 : phantomMedian (piecewiseUniformFamily 4) P2 (1 / 2) 0 = 1 / 2 := by
  simp [phantomMedian, med, sortedVals, piecewiseUniformFamily, vote, P2, vQ, List.range_succ,
    List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem u2_1 : phantomMedian (piecewiseUniformFamily 4) P2 (1 / 2) 1 = 1 / 2 := by
  simp [phantomMedian, med, sortedVals, piecewiseUniformFamily, vote, P2, vQ, List.range_succ,
    List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem u2_2 : phantomMedian (piecewiseUniformFamily 4) P2 (1 / 2) 2 = 0 := by
  simp [phantomMedian, med, sortedVals, piecewiseUniformFamily, vote, P2, vQ, List.range_succ,
    List.ofFn_succ]
  norm_num [List.insertionSort, List.orderedInsert]
theorem ladder_P1 : welfare P1 (ladder P1) = 11 / 6 := by
  have h := mp_eq pf_ladder (by norm_num) (by norm_num) P1 (11 / 12) ⟨by norm_num, by norm_num⟩
    (by rw [Fin.sum_univ_three, l1_0, l1_1, l1_2]; norm_num)
  show welfare P1 (movingPhantom ladderFamily P1) = _
  rw [h]
  simp only [welfare, utility, overlap, Fin.sum_univ_four, Fin.sum_univ_three, l1_0, l1_1, l1_2]
  simp [vote, P1, vP]
  norm_num
theorem pu_P1 : welfare P1 (piecewiseUniform P1) = 9 / 5 := by
  have h := mp_eq pf_piecewiseUniform (by norm_num) (by norm_num) P1 (9 / 10)
    ⟨by norm_num, by norm_num⟩ (by rw [Fin.sum_univ_three, u1_0, u1_1, u1_2]; norm_num)
  show welfare P1 (movingPhantom piecewiseUniformFamily P1) = _
  rw [h]
  simp only [welfare, utility, overlap, Fin.sum_univ_four, Fin.sum_univ_three, u1_0, u1_1, u1_2]
  simp [vote, P1, vP]
  norm_num
theorem ladder_P2 : welfare P2 (ladder P2) = 17 / 6 := by
  have h := mp_eq pf_ladder (by norm_num) (by norm_num) P2 (2 / 3) ⟨by norm_num, by norm_num⟩
    (by rw [Fin.sum_univ_three, l2_0, l2_1, l2_2]; norm_num)
  show welfare P2 (movingPhantom ladderFamily P2) = _
  rw [h]
  simp only [welfare, utility, overlap, Fin.sum_univ_four, Fin.sum_univ_three, l2_0, l2_1, l2_2]
  simp [vote, P2, vQ]
  norm_num
theorem pu_P2 : welfare P2 (piecewiseUniform P2) = 3 := by
  have h := mp_eq pf_piecewiseUniform (by norm_num) (by norm_num) P2 (1 / 2)
    ⟨by norm_num, by norm_num⟩ (by rw [Fin.sum_univ_three, u2_0, u2_1, u2_2]; norm_num)
  show welfare P2 (movingPhantom piecewiseUniformFamily P2) = _
  rw [h]
  simp only [welfare, utility, overlap, Fin.sum_univ_four, Fin.sum_univ_three, u2_0, u2_1, u2_2]
  simp [vote, P2, vQ]
  norm_num
theorem util_max (B : Mechanism) (hB : IsMovingPhantomMech B) : WelfareDominates util B := by
  obtain ⟨F, hF, hBF⟩ := hB
  refine dom_of_thr util B utilFamily F pf_util hF (induced_movingPhantom pf_util) hBF ?_
  intro n hn t ht t' ht' k hk hlt k' hkk' hk'
  have hs := hF n hn
  have hle1 : F n k t' ≤ 1 := (hs.2.2.1 k hk ht').2
  have hge0 : 0 ≤ F n k' t' := (hs.2.2.1 k' hk' ht').1
  simp only [utilFamily] at hlt ⊢
  have hx : t * ((n : ℝ) + 1) - k < 1 := by
    by_contra hc
    push Not at hc
    rw [min_eq_left hc, max_eq_right zero_le_one] at hlt
    linarith
  have hkk'r : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
  rw [max_eq_left (min_le_of_right_le (by linarith))]
  exact hge0
theorem constant_min (B : Mechanism) (hB : IsMovingPhantomMech B) :
    WelfareDominates B constantMech := by
  obtain ⟨F, hF, hBF⟩ := hB
  refine dom_of_thr B constantMech F constantFamily hF pf_constant hBF
    (induced_movingPhantom pf_constant) ?_
  intro n hn t ht t' ht' k hk hlt k' hkk' hk'
  simp only [constantFamily] at hlt ⊢
  exact (ps_antitone (hF n hn) ht hkk'.le hk').trans hlt.le
theorem utilProp_max (B : Mechanism) (hB : IsMovingPhantomMech B) (hsm : SMProportional B) :
    WelfareDominates utilProp B := by
  obtain ⟨F, hF, hBF⟩ := hB
  obtain ⟨G, hG, hBG, hcap⟩ := lemma5_cap hF hBF hsm
  refine dom_of_thr utilProp B utilPropFamily G pf_utilProp hG
    (induced_movingPhantom pf_utilProp) hBG ?_
  intro n hn t ht t' ht' k hk hlt k' hkk' hk'
  have hs := hG n hn
  have hcapk := hcap n hn k hk t' ht'
  have hge0 : 0 ≤ G n k' t' := (hs.2.2.1 k' hk' ht').1
  have hc1 := div_le_one' hn hk
  have hc0 := div_nonneg' hk
  simp only [utilPropFamily] at hlt ⊢
  have hx : t * ((n : ℝ) + 1) - k < ((n : ℝ) - k) / n := by
    by_contra hc
    push Not at hc
    rw [min_eq_left hc, max_eq_right hc0] at hlt
    linarith
  have hkk'r : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
  rw [max_eq_left (min_le_of_right_le (by linarith))]
  exact hge0
theorem fan_min (B : Mechanism) (hB : IsMovingPhantomMech B) (hsm : SMProportional B) :
    WelfareDominates B fan := by
  obtain ⟨F, hF, hBF⟩ := hB
  obtain ⟨G, hG, hBG, hcap⟩ := lemma5_cap hF hBF hsm
  refine dom_of_thr B fan G fanFamily hG pf_fan hBG (induced_movingPhantom pf_fan) ?_
  intro n hn t ht t' ht' k hk hlt k' hkk' hk'
  simp only [fanFamily] at hlt ⊢
  refine le_min (hcap n hn k' hk' t ht) ?_
  exact (ps_antitone (hG n hn) ht hkk'.le hk').trans (hlt.le.trans (min_le_right _ _))
theorem pu_dom_im : WelfareDominates piecewiseUniform independentMarkets := by
  refine dom_of_thr piecewiseUniform independentMarkets piecewiseUniformFamily
    independentMarketsFamily pf_piecewiseUniform pf_independentMarkets
    (induced_movingPhantom pf_piecewiseUniform) (induced_movingPhantom pf_independentMarkets) ?_
  intro n hn t ht t' _
  exact thr_star n (fun k => piecewiseUniformFamily n k t) t' (pu_star hn ht)
theorem ladder_dom_im : WelfareDominates ladder independentMarkets := by
  refine dom_of_thr ladder independentMarkets ladderFamily
    independentMarketsFamily pf_ladder pf_independentMarkets
    (induced_movingPhantom pf_ladder) (induced_movingPhantom pf_independentMarkets) ?_
  intro n hn t ht t' _
  exact thr_star n (fun k => ladderFamily n k t) t' (ladder_star hn ht)
theorem fan_dom_gm : WelfareDominates fan greedyMax := by
  refine dom_of_thr fan greedyMax fanFamily greedyMaxFamily pf_fan pf_greedyMax
    (induced_movingPhantom pf_fan) (induced_movingPhantom pf_greedyMax) ?_
  intro n hn t ht t' ht' k hk hlt k' hkk' hk'
  simp only [greedyMaxFamily] at hlt ⊢
  rcases eq_or_lt_of_le hk' with heq | hlt'
  · subst heq
    simp only [fanFamily, sub_self, zero_div, min_eq_left ht.1, mul_zero]
    simp
  · have hnk' : (1 : ℝ) ≤ (n : ℝ) - k' := by
      have : (k' : ℝ) + 1 ≤ n := by exact_mod_cast hlt'
      linarith
    rw [min_eq_left hnk', mul_one]
    have h1 : t' * min 1 ((n : ℝ) - k) ≤ t' :=
      mul_le_of_le_one_right ht'.1 (min_le_left _ _)
    exact (ps_antitone (ps_fan n hn) ht hkk'.le hk').trans (hlt.le.trans h1)
theorem pu_not_dom_ladder : ¬ WelfareDominates piecewiseUniform ladder := by
  intro h
  have := h 4 3 (by norm_num) (by norm_num) P1
  rw [ladder_P1, pu_P1] at this
  norm_num at this
theorem ladder_not_dom_pu : ¬ WelfareDominates ladder piecewiseUniform := by
  intro h
  have := h 4 3 (by norm_num) (by norm_num) P2
  rw [ladder_P2, pu_P2] at this
  norm_num at this
end BudgetWelfare.MP3
open BudgetWelfare in
theorem solution :
    (∀ B : Mechanism, IsMovingPhantomMech B → WelfareDominates util B) ∧
    (∀ B : Mechanism, IsMovingPhantomMech B → WelfareDominates B constantMech) ∧
    (∀ B : Mechanism, IsMovingPhantomMech B → SMProportional B →
      WelfareDominates utilProp B) ∧
    (∀ B : Mechanism, IsMovingPhantomMech B → SMProportional B → WelfareDominates B fan) ∧
    WelfareDominates piecewiseUniform independentMarkets ∧
    WelfareDominates ladder independentMarkets ∧
    ¬ WelfareDominates piecewiseUniform ladder ∧ ¬ WelfareDominates ladder piecewiseUniform ∧
    WelfareDominates fan greedyMax :=
  ⟨MP3.util_max, MP3.constant_min, MP3.utilProp_max, MP3.fan_min, MP3.pu_dom_im,
    MP3.ladder_dom_im, MP3.pu_not_dom_ladder, MP3.ladder_not_dom_pu, MP3.fan_dom_gm⟩
