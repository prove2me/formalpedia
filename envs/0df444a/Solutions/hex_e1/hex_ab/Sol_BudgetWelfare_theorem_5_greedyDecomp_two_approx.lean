-- Prove2me | solution 1 for BudgetWelfare.theorem_5_greedyDecomp_two_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:23:10.904409+00:00
-- url     : https://prove2.me/submissions/d27df4d8-0796-4dc6-ba9e-952a546f13ce

import Mathlib
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom
import Definitions.hex_2d.hex_3f.Def_BudgetWelfare_GreedyDecomp
import Definitions.hex_36.hex_16.Def_BudgetWelfare_UpperRangeRespect
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable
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
namespace GD
open Finset
variable {n m : ℕ} (P : Profile n m)
lemma pay_nonneg (k : ℕ) (s : GreedyState n m) (τ : ℝ) (i : Fin n) (j : Fin m) :
    0 ≤ greedyPayment P k s τ i j := by
  unfold greedyPayment; split_ifs <;> simp
lemma pay_eq_zero_of_b (k : ℕ) (s : GreedyState n m) (τ : ℝ) (i : Fin n) (j : Fin m)
    (hb : s.b i ≤ 0) : greedyPayment P k s τ i j = 0 := by
  unfold greedyPayment
  rw [if_neg]
  intro h
  simp only [greedyNplus, greedyEligible, Finset.mem_filter, Finset.mem_univ, true_and] at h
  linarith [h.1.1]
lemma pay_eq_zero_of_le (k : ℕ) (s : GreedyState n m) (τ : ℝ) (i : Fin n) (j : Fin m)
    (hτ : τ ≤ s.a j) : greedyPayment P k s τ i j = 0 := by
  unfold greedyPayment
  split_ifs
  · apply max_eq_left
    apply div_nonpos_of_nonpos_of_nonneg
    · linarith [min_le_right (mu P k j) τ]
    · positivity
  · rfl
lemma pay_continuous (k : ℕ) (s : GreedyState n m) (i : Fin n) (j : Fin m) :
    Continuous (fun τ => greedyPayment P k s τ i j) := by
  unfold greedyPayment; split_ifs <;> fun_prop
def feas (k : ℕ) (s : GreedyState n m) : Set ℝ :=
  {τ : ℝ | τ ≤ 1 ∧ ∀ i, ∑ j, greedyPayment P k s τ i j ≤ s.b i}
lemma tau_eq (k : ℕ) (s : GreedyState n m) : greedyTauStar P k s = sSup (feas P k s) := rfl
lemma feas_closed (k : ℕ) (s : GreedyState n m) : IsClosed (feas P k s) := by
  have : feas P k s = {τ : ℝ | τ ≤ 1} ∩ ⋂ i, {τ : ℝ | ∑ j, greedyPayment P k s τ i j ≤ s.b i} := by
    ext τ; simp [feas]
  rw [this]
  exact (isClosed_le continuous_id continuous_const).inter
    (isClosed_iInter fun i => isClosed_le
      (continuous_finsetSum _ fun j _ => pay_continuous P k s i j) continuous_const)
lemma feas_bdd (k : ℕ) (s : GreedyState n m) : BddAbove (feas P k s) := ⟨1, fun _ hx => hx.1⟩
lemma zero_mem_feas (k : ℕ) (s : GreedyState n m) (ha : ∀ j, 0 ≤ s.a j) (hb : ∀ i, 0 ≤ s.b i) :
    (0 : ℝ) ∈ feas P k s := by
  refine ⟨by norm_num, fun i => ?_⟩
  rw [Finset.sum_eq_zero (fun j _ => pay_eq_zero_of_le P k s 0 i j (ha j))]
  exact hb i
lemma tau_mem (k : ℕ) (s : GreedyState n m) (ha : ∀ j, 0 ≤ s.a j) (hb : ∀ i, 0 ≤ s.b i) :
    greedyTauStar P k s ∈ feas P k s :=
  (feas_closed P k s).csSup_mem ⟨0, zero_mem_feas P k s ha hb⟩ (feas_bdd P k s)
lemma tau_le_one (k : ℕ) (s : GreedyState n m) (ha : ∀ j, 0 ≤ s.a j) (hb : ∀ i, 0 ≤ s.b i) :
    greedyTauStar P k s ≤ 1 := (tau_mem P k s ha hb).1
lemma progress (k : ℕ) (s : GreedyState n m) (ha : ∀ j, 0 ≤ s.a j) (hb : ∀ i, 0 ≤ s.b i)
    (hτ : greedyTauStar P k s < 1) :
    ∃ i, 0 < s.b i ∧ ∑ j, greedyPayment P k s (greedyTauStar P k s) i j = s.b i := by
  by_contra hcon
  push Not at hcon
  have hmem := tau_mem P k s ha hb
  obtain ⟨τs, hτs⟩ : ∃ τs, τs = greedyTauStar P k s := ⟨_, rfl⟩
  rw [← hτs] at hmem hτ hcon
  set F := univ.filter (fun i => 0 < s.b i) with hF
  let U : Set ℝ := ⋂ i ∈ F, {τ : ℝ | ∑ j, greedyPayment P k s τ i j < s.b i}
  have hU : IsOpen U := isOpen_biInter_finset fun i _ =>
    isOpen_lt (continuous_finsetSum _ fun j _ => pay_continuous P k s i j) continuous_const
  have hτU : τs ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i hi
    have hi' : 0 < s.b i := by simpa [hF] using hi
    exact lt_of_le_of_ne (hmem.2 i) (hcon i hi')
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU τs hτU
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (ε / 2) ((1 - τs) / 2) := ⟨_, rfl⟩
  have hδ1 : δ ≤ ε / 2 := hδdef ▸ min_le_left _ _
  have hδ2 : δ ≤ (1 - τs) / 2 := hδdef ▸ min_le_right _ _
  have hδ : 0 < δ := by rw [hδdef]; exact lt_min (by linarith) (by linarith)
  have hmemδ : τs + δ ∈ feas P k s := by
    refine ⟨by linarith, fun i => ?_⟩
    by_cases hbi : 0 < s.b i
    · have hin : τs + δ ∈ U := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show τs + δ - τs = δ by ring, abs_of_pos hδ]
        linarith)
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hin
      exact (hin i (by simpa [hF] using hbi)).le
    · have h0 : s.b i = 0 := le_antisymm (not_lt.mp hbi) (hb i)
      rw [Finset.sum_eq_zero (fun j _ => pay_eq_zero_of_b P k s _ i j h0.le), h0]
  have := le_csSup (feas_bdd P k s) hmemδ
  rw [← tau_eq, ← hτs] at this
  linarith
lemma sum_pay_i (k : ℕ) (s : GreedyState n m) (τ : ℝ) (j : Fin m) :
    ∑ i, greedyPayment P k s τ i j =
      if (greedyNplus P s j).Nonempty then max 0 (min (mu P k j) τ - s.a j) else 0 := by
  unfold greedyPayment
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  split_ifs with h
  · have hc : (0 : ℝ) < (greedyNplus P s j).card := by exact_mod_cast h.card_pos
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_div_cancel₀ _ hc.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
lemma sum_pay_i_le (k : ℕ) (s : GreedyState n m) (τ : ℝ) (j : Fin m) :
    ∑ i, greedyPayment P k s τ i j ≤ max 0 (min (mu P k j) τ - s.a j) := by
  rw [sum_pay_i]; split_ifs
  · exact le_rfl
  · exact le_max_left _ _
lemma step_a (k : ℕ) (s : GreedyState n m) (j : Fin m) : (greedyInnerStep P k s).a j =
    s.a j + ∑ i, greedyPayment P k s (greedyTauStar P k s) i j := rfl
lemma step_b (k : ℕ) (s : GreedyState n m) (i : Fin n) : (greedyInnerStep P k s).b i =
    s.b i - ∑ j, greedyPayment P k s (greedyTauStar P k s) i j := rfl
lemma step_a_ge (k : ℕ) (s : GreedyState n m) (j : Fin m) : s.a j ≤ (greedyInnerStep P k s).a j := by
  rw [step_a]; linarith [Finset.sum_nonneg fun i (_ : i ∈ univ) =>
    pay_nonneg P k s (greedyTauStar P k s) i j]
lemma step_b_le (k : ℕ) (s : GreedyState n m) (i : Fin n) : (greedyInnerStep P k s).b i ≤ s.b i := by
  rw [step_b]; linarith [Finset.sum_nonneg fun j (_ : j ∈ univ) =>
    pay_nonneg P k s (greedyTauStar P k s) i j]
lemma step_b_zero (k : ℕ) (s : GreedyState n m) (i : Fin n) (h : s.b i = 0) :
    (greedyInnerStep P k s).b i = 0 := by
  rw [step_b, Finset.sum_eq_zero (fun j _ => pay_eq_zero_of_b P k s _ i j h.le), h]; simp
structure Inv (P : Profile n m) (k : ℕ) (s : GreedyState n m) : Prop where
  a_nonneg : ∀ j, 0 ≤ s.a j
  a_le : ∀ j, s.a j ≤ mu P k j
  b_nonneg : ∀ i, 0 ≤ s.b i
  b_le : ∀ i, s.b i ≤ 1 / (n : ℝ)
  total : ∑ j, s.a j + ∑ i, s.b i = 1
lemma step_inv {k : ℕ} {s : GreedyState n m} (h : Inv P k s) : Inv P k (greedyInnerStep P k s) := by
  have hmem := tau_mem P k s h.a_nonneg h.b_nonneg
  refine ⟨fun j => (h.a_nonneg j).trans (step_a_ge P k s j), fun j => ?_, fun i => ?_,
    fun i => (step_b_le P k s i).trans (h.b_le i), ?_⟩
  · rw [step_a]
    have h1 := sum_pay_i_le P k s (greedyTauStar P k s) j
    have h2 : max 0 (min (mu P k j) (greedyTauStar P k s) - s.a j) ≤ mu P k j - s.a j :=
      max_le (by linarith [h.a_le j]) (by linarith [min_le_left (mu P k j) (greedyTauStar P k s)])
    linarith
  · rw [step_b]; linarith [hmem.2 i]
  · have := h.total
    simp only [step_a, step_b, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun j i => greedyPayment P k s (greedyTauStar P k s) i j)]
    linarith
lemma iter_inv {k : ℕ} {s : GreedyState n m} (h : Inv P k s) (r : ℕ) :
    Inv P k (greedyInnerIter P k s r) := by
  induction r with
  | zero => exact h
  | succ r ih => exact step_inv P ih
lemma iter_a_ge (k : ℕ) (s : GreedyState n m) (r : ℕ) (j : Fin m) :
    s.a j ≤ (greedyInnerIter P k s r).a j := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans (step_a_ge P k _ j)
lemma iter_b_zero (k : ℕ) (s : GreedyState n m) (r : ℕ) (i : Fin n) (h : s.b i = 0) :
    (greedyInnerIter P k s r).b i = 0 := by
  induction r with
  | zero => exact h
  | succ r ih => exact step_b_zero P k _ i ih
lemma terminates {k : ℕ} {s : GreedyState n m} (h : Inv P k s) : GreedyInnerTerminates P k s := by
  by_contra hnt
  unfold GreedyInnerTerminates at hnt
  push Not at hnt
  have hlt : ∀ r, greedyTauStar P k (greedyInnerIter P k s r) < 1 := fun r =>
    lt_of_le_of_ne (tau_le_one P k _ (iter_inv P h r).a_nonneg (iter_inv P h r).b_nonneg) (hnt r)
  have hcard : ∀ r, r ≤ (univ.filter (fun i => (greedyInnerIter P k s r).b i = 0)).card := by
    intro r
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      obtain ⟨i0, hpos, heq⟩ := progress P k _ (iter_inv P h r).a_nonneg
        (iter_inv P h r).b_nonneg (hlt r)
      have hnot : i0 ∉ univ.filter (fun i => (greedyInnerIter P k s r).b i = 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpos.ne'
      have hsub : insert i0 (univ.filter (fun i => (greedyInnerIter P k s r).b i = 0)) ⊆
          univ.filter (fun i => (greedyInnerIter P k s (r + 1)).b i = 0) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        show (greedyInnerStep P k (greedyInnerIter P k s r)).b x = 0
        rcases hx with rfl | hx
        · rw [step_b, heq]; ring
        · exact step_b_zero P k _ x hx
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at this
      omega
  have h1 := hcard (n + 1)
  have h2 := Finset.card_le_univ (univ.filter (fun i => (greedyInnerIter P k s (n + 1)).b i = 0))
  simp only [Fintype.card_fin] at h2
  omega
lemma loop_spec {k : ℕ} {s : GreedyState n m} (h : Inv P k s) :
    ∃ s0, Inv P k s0 ∧ greedyTauStar P k s0 = 1 ∧
      greedyInnerLoop P k s = greedyInnerStep P k s0 := by
  have ht := terminates P h
  refine ⟨greedyInnerIter P k s (Nat.find ht), iter_inv P h _, Nat.find_spec ht, ?_⟩
  unfold greedyInnerLoop
  rw [dif_pos ht]
lemma loop_inv {k : ℕ} {s : GreedyState n m} (h : Inv P k s) : Inv P k (greedyInnerLoop P k s) := by
  obtain ⟨s0, h0, -, heq⟩ := loop_spec P h
  rw [heq]; exact step_inv P h0
lemma loop_a_ge (k : ℕ) (s : GreedyState n m) (j : Fin m) : s.a j ≤ (greedyInnerLoop P k s).a j := by
  unfold greedyInnerLoop
  split_ifs
  · exact (iter_a_ge P k s _ j).trans (step_a_ge P k _ j)
  · exact le_rfl
lemma loop_b_zero (k : ℕ) (s : GreedyState n m) (i : Fin n) (h : s.b i = 0) :
    (greedyInnerLoop P k s).b i = 0 := by
  unfold greedyInnerLoop
  split_ifs
  · exact step_b_zero P k _ i (iter_b_zero P k s _ i h)
  · exact h
lemma inv_mono {k k' : ℕ} {s : GreedyState n m} (h : Inv P k s) (hkk' : k ≤ k') (hk' : k' ≤ n) :
    Inv P k' s :=
  ⟨h.a_nonneg, fun j => (h.a_le j).trans (mu_mono P j hkk' hk'), h.b_nonneg, h.b_le, h.total⟩
lemma outer_succ (k : ℕ) : greedyOuter P (k + 1) = greedyInnerLoop P (k + 1) (greedyOuter P k) := rfl
lemma outer_inv (hn : 1 ≤ n) : ∀ k ≤ n, Inv P k (greedyOuter P k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun j => le_rfl, fun j => by simp [greedyOuter, greedyInit, mu_zero],
      fun i => by simp [greedyOuter, greedyInit], fun i => le_rfl, ?_⟩
    simp only [greedyOuter, greedyInit, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, zero_add]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  | succ k ih =>
    intro hk
    rw [outer_succ]
    exact loop_inv P (inv_mono P (ih (by omega)) (by omega) hk)
lemma outer_a_mono {k k' : ℕ} (hkk' : k ≤ k') (j : Fin m) :
    (greedyOuter P k).a j ≤ (greedyOuter P k').a j := by
  induction k', hkk' using Nat.le_induction with
  | base => exact le_rfl
  | succ k' _ ih => rw [outer_succ]; exact ih.trans (loop_a_ge P _ _ j)
lemma outer_b_zero {k k' : ℕ} (hkk' : k ≤ k') (i : Fin n) (h : (greedyOuter P k).b i = 0) :
    (greedyOuter P k').b i = 0 := by
  induction k', hkk' using Nat.le_induction with
  | base => exact h
  | succ k' _ ih => rw [outer_succ]; exact loop_b_zero P _ _ i ih
lemma outer_end (hn : 1 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (j : Fin m) :
    (greedyOuter P k).a j = mu P k j ∨
      ∀ i, (greedyOuter P k).a j < vote P i j → (greedyOuter P k).b i = 0 := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  have hinv := inv_mono P (outer_inv P hn k0 (by omega)) (Nat.le_succ k0) hkn
  obtain ⟨s0, h0, hτ, heq⟩ := loop_spec P hinv
  rw [outer_succ, heq]
  by_cases hN : (greedyNplus P s0 j).Nonempty
  · left
    rw [step_a, sum_pay_i, if_pos hN, hτ, min_eq_left (mu_le_one P _ j),
      max_eq_right (by linarith [h0.a_le j])]
    ring
  · right
    intro i hi
    apply step_b_zero
    have hlt : s0.a j < vote P i j := lt_of_le_of_lt (step_a_ge P _ s0 j) hi
    by_contra hb
    have hbpos : 0 < s0.b i := lt_of_le_of_ne (h0.b_nonneg i) (Ne.symm hb)
    have hel : i ∈ greedyEligible P s0 j := by
      simp only [greedyEligible, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hbpos, hlt⟩
    obtain ⟨i', hi', hmax⟩ := Finset.exists_max_image (greedyEligible P s0 j) (fun i => vote P i j)
      ⟨i, hel⟩
    apply hN
    exact ⟨i', by simp only [greedyNplus, Finset.mem_filter]; exact ⟨hi', hmax⟩⟩
lemma final_b_zero (hn : 1 ≤ n) (i : Fin n) : (greedyOuter P n).b i = 0 := by
  have hinv := outer_inv P hn n le_rfl
  by_contra hb
  have hbpos : 0 < (greedyOuter P n).b i := lt_of_le_of_ne (hinv.b_nonneg i) (Ne.symm hb)
  have hsb : (greedyOuter P n).b i ≤ ∑ i', (greedyOuter P n).b i' :=
    Finset.single_le_sum (fun i' _ => hinv.b_nonneg i') (Finset.mem_univ i)
  have hsum : ∑ j, (greedyOuter P n).a j < ∑ j, vote P i j := by
    rw [sum_vote]; linarith [hinv.total]
  obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt hsum
  rcases outer_end P hn n hn le_rfl j with h | h
  · linarith [vote_le_mu_n P i j]
  · exact hb (h i hj)
end GD
open Finset in
theorem greedyDecomp_cert {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m) :
    (greedyDecomp P : Fin m → ℝ) ∈ stdSimplex ℝ (Fin m) ∧
    UpperRangeRespectAt P (greedyDecomp P) ∧
    ∃ K : Fin n → ℕ, (∀ i, 1 ≤ K i ∧ K i ≤ n) ∧
      (∀ k, 1 ≤ k → k ≤ n →
        ((univ.filter (fun i => K i ≤ k)).card : ℝ) / n ≤
          overlap (greedyDecomp P) (fun j => mu P k j)) ∧
      (∀ (i : Fin n) (j : Fin m) (k : ℕ), 1 ≤ k → k ≤ n →
        (greedyDecomp P : Fin m → ℝ) j < mu P k j →
        (greedyDecomp P : Fin m → ℝ) j < vote P i j → K i ≤ k) := by
  have hgd : (greedyDecomp P : Fin m → ℝ) = (greedyOuter P n).a := rfl
  rw [hgd]
  have hinv := GD.outer_inv P hn n le_rfl
  have hex : ∀ i, ∃ k, 1 ≤ k ∧ k ≤ n ∧ (greedyOuter P k).b i = 0 :=
    fun i => ⟨n, hn, le_rfl, GD.final_b_zero P hn i⟩
  classical
  refine ⟨⟨hinv.a_nonneg, ?_⟩, fun j => ?_, fun i => Nat.find (hex i), fun i => ?_, ?_, ?_⟩
  · have := hinv.total
    rw [Finset.sum_eq_zero (fun i _ => GD.final_b_zero P hn i)] at this
    linarith
  · obtain ⟨i, hi⟩ := exists_vote_eq_mu P hn le_rfl j
    exact ⟨i, hi ▸ hinv.a_le j⟩
  · obtain ⟨h1, h2, -⟩ := Nat.find_spec (hex i)
    exact ⟨h1, h2⟩
  · intro k hk1 hkn
    have hk := GD.outer_inv P hn k hkn
    have hzero : ∀ i, Nat.find (hex i) ≤ k → (greedyOuter P k).b i = 0 := by
      intro i hi
      obtain ⟨-, -, h0⟩ := Nat.find_spec (hex i)
      exact GD.outer_b_zero P hi i h0
    have hb_le : ∑ i, (greedyOuter P k).b i ≤
        ∑ i, (if Nat.find (hex i) ≤ k then (0 : ℝ) else 1 / (n : ℝ)) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · rw [hzero i h]
      · exact hk.b_le i
    rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul, zero_add] at hb_le
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin n))) (fun i => Nat.find (hex i) ≤ k)
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hov : ∑ j, (greedyOuter P k).a j ≤ overlap (greedyOuter P n).a (fun j => mu P k j) := by
      unfold overlap
      apply Finset.sum_le_sum
      intro j _
      exact le_min (GD.outer_a_mono P hkn j) (hk.a_le j)
    have htot := hk.total
    have hcR : ((univ.filter (fun i => Nat.find (hex i) ≤ k)).card : ℝ) +
        ((univ.filter (fun i => ¬ Nat.find (hex i) ≤ k)).card : ℝ) = n := by exact_mod_cast hcard
    rw [div_le_iff₀ hnR]
    have : ((univ.filter (fun i => ¬ Nat.find (hex i) ≤ k)).card : ℝ) * (1 / (n : ℝ)) * n =
        ((univ.filter (fun i => ¬ Nat.find (hex i) ≤ k)).card : ℝ) := by field_simp
    nlinarith
  · intro i j k hk1 hkn hlt hv
    have hle := GD.outer_a_mono P hkn j
    rcases GD.outer_end P hn k hk1 hkn j with h | h
    · linarith
    · exact Nat.find_min' (hex i) ⟨hk1, hkn, h i (lt_of_le_of_lt hle hv)⟩
end BudgetWelfare
namespace BudgetWelfare.T5
open Finset
theorem min_sub_min_le (p y z : ℝ) (hyz : y ≤ z) :
    min p z - min p y ≤ if y < p then z - y else 0 := by
  split_ifs with h
  · simp only [min_def]; split_ifs <;> linarith
  · push Not at h; rw [min_eq_left h, min_eq_left (h.trans hyz)]; simp
theorem min_sub_min_nonneg (p y z : ℝ) (hyz : y ≤ z) : 0 ≤ min p z - min p y := by
  have := min_le_min_left p hyz; linarith
theorem min_sub_min_eq (p y z : ℝ) (hyz : y ≤ z) (hp : z ≤ p) : min p z - min p y = z - y := by
  rw [min_eq_right hp, min_eq_right (hyz.trans hp)]
noncomputable def G {n m : ℕ} (P : Profile n m) (j : Fin m) (y : ℝ) : ℝ := ∑ i, min (vote P i j) y
theorem welfare_eq {n m : ℕ} (P : Profile n m) (y : Fin m → ℝ) :
    welfare P y = ∑ j, G P j (y j) := by
  unfold welfare utility overlap G; exact Finset.sum_comm
theorem G_sub_le_card {n m : ℕ} (P : Profile n m) (j : Fin m) {y z : ℝ} (hyz : y ≤ z) :
    G P j z - G P j y ≤ ((univ.filter (fun i => y < vote P i j)).card : ℝ) * (z - y) := by
  classical
  unfold G
  rw [← sum_sub_distrib]
  calc ∑ i, (min (vote P i j) z - min (vote P i j) y)
      ≤ ∑ i, (if y < vote P i j then z - y else 0) :=
        sum_le_sum fun i _ => min_sub_min_le _ _ _ hyz
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (P : Profile n m) (b : Fin m → ℝ)
    (hb : IsDecomposable P b) :
    welfare P b ≤ (2 - 1 / ((n : ℝ) - 1)) * welfare P (greedyDecomp P) := by
  classical
  obtain ⟨hxs, hurr, K, hK, hA, hB⟩ := greedyDecomp_cert (by omega : 1 ≤ n) hm P
  obtain ⟨x, hx⟩ : ∃ x : Fin m → ℝ, x = greedyDecomp P := ⟨_, rfl⟩
  rw [← hx] at hxs hurr hA hB ⊢
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hb
  have hn0 : (0:ℝ) < n := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hbsum : ∑ j, b j = 1 := by
    simp_rw [← hc3]; rw [sum_comm]; simp only [hc2, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]; field_simp
  have mu1_le_vote : ∀ i j, mu P 1 j ≤ vote P i j := fun i j =>
    (mu_le_iff P le_rfl (by omega) j (vote P i j)).2
      (card_pos.mpr ⟨i, mem_filter.2 ⟨mem_univ _, le_rfl⟩⟩)
  have hmu1 : ∀ j, mu P 1 j ≤ x j := by
    intro j
    by_contra hlt
    push Not at hlt
    have hKi : ∀ i, K i ≤ 1 := fun i =>
      hB i j 1 le_rfl (by omega) hlt (hlt.trans_le (mu1_le_vote i j))
    have h1 := hA 1 le_rfl (by omega)
    have hfil : univ.filter (fun i => K i ≤ 1) = univ := by
      ext i; simp [hKi i]
    rw [hfil, card_univ, Fintype.card_fin, div_self hn0.ne'] at h1
    have h2 : overlap x (fun j => mu P 1 j) < ∑ j, mu P 1 j := by
      unfold overlap
      exact sum_lt_sum (fun j' _ => min_le_right _ _)
        ⟨j, mem_univ _, by rw [min_eq_left hlt.le]; exact hlt⟩
    have h3 : ∑ j, mu P 1 j ≤ 1 := by
      rw [← sum_vote P ⟨0, by omega⟩]
      exact sum_le_sum fun j' _ => mu1_le_vote _ _
    linarith
  have hcard : ∀ j, (univ.filter (fun i => x j < vote P i j)).card ≤ n - 1 := by
    intro j
    have h := (lt_mu_iff P (k := 1) le_rfl (by omega) j (x j))
    have : ¬ x j < mu P 1 j := not_lt.2 (hmu1 j)
    rw [h] at this
    omega
  have hcardle : ∀ j, (univ.filter (fun i => x j < vote P i j)).card ≤ n := fun j =>
    (card_filter_le _ _).trans (by simp)
  set δ : Fin m → ℝ := fun j => G P j (b j) - G P j (x j) with hδ
  have hKpos : ∀ i, (0:ℝ) < (n:ℝ) + 1 - K i := by
    intro i; have : (K i : ℝ) ≤ n := by exact_mod_cast (hK i).2
    linarith
  have hδ1 : ∀ j, x j < b j → δ j ≤ ((n:ℝ) - 1) * (b j - x j) := by
    intro j hj
    refine (G_sub_le_card P j hj.le).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have := hcard j
    have h' : ((univ.filter (fun i => x j < vote P i j)).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at h'
  have hδ2 : ∀ j, x j < b j → δ j ≤ ∑ i, c i j * ((n:ℝ) + 1 - K i) := by
    intro j hj
    set N := (univ.filter (fun i => x j < vote P i j)).card with hN
    have hsum0 : 0 ≤ ∑ i, c i j * ((n:ℝ) + 1 - K i) :=
      sum_nonneg fun i _ => mul_nonneg (hc1 i j).1 (hKpos i).le
    have hd := G_sub_le_card P j hj.le
    rw [← hN] at hd
    by_cases hN0 : N = 0
    · rw [hN0] at hd; simp only [Nat.cast_zero, zero_mul] at hd
      exact hd.trans hsum0
    have hNn : N ≤ n := hcardle j
    have hκ1 : 1 ≤ n + 1 - N := by omega
    have hκn : n + 1 - N ≤ n := by omega
    have hxκ : x j < mu P (n + 1 - N) j := (lt_mu_iff P hκ1 hκn j (x j)).2 (by omega)
    have hx0 : 0 ≤ x j := hxs.1 j
    calc δ j ≤ (N : ℝ) * (b j - x j) := hd
      _ ≤ (N : ℝ) * b j := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = ∑ i, c i j * N := by rw [← hc3 j, mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, c i j * ((n:ℝ) + 1 - K i) := by
        refine sum_le_sum fun i _ => ?_
        rcases (hc1 i j).1.eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · have hKi : K i ≤ n + 1 - N :=
            hB i j (n + 1 - N) hκ1 hκn hxκ (lt_of_lt_of_le hj (hc4 i j hpos))
          have : K i + N ≤ n + 1 := by omega
          have h' : (K i : ℝ) + N ≤ n + 1 := by exact_mod_cast this
          exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
  have hδ3 : ∀ j, b j < x j → x j - b j ≤ -δ j := by
    intro j hj
    obtain ⟨i0, hi0⟩ := hurr j
    have e : -δ j = ∑ i, (min (vote P i j) (x j) - min (vote P i j) (b j)) := by
      simp only [hδ, G]; rw [← sum_sub_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e, ← min_sub_min_eq (vote P i0 j) (b j) (x j) hj.le hi0]
    exact single_le_sum (f := fun i => min (vote P i j) (x j) - min (vote P i j) (b j))
      (fun i _ => min_sub_min_nonneg _ _ _ hj.le) (mem_univ i0)
  set u : Fin m → ℝ := fun j => if x j < b j then δ j else 0 with hu
  set e : Fin m → ℝ := fun j => max (b j - x j) 0 with he
  set f : Fin m → ℝ := fun j => max (x j - b j) 0 with hf
  have hδu : ∀ j, δ j ≤ u j - f j := by
    intro j
    rcases lt_trichotomy (x j) (b j) with h | h | h
    · simp only [hu, hf, if_pos h]; rw [max_eq_right (by linarith)]; ring_nf; rfl
    · simp only [hu, hf, hδ, h, lt_irrefl, if_false]; simp
    · simp only [hu, hf, if_neg (not_lt.2 h.le)]; rw [max_eq_left (by linarith)]
      have := hδ3 j h; linarith
  have hue : ∀ j, u j ≤ ((n:ℝ) - 1) * e j := by
    intro j
    by_cases h : x j < b j
    · simp only [hu, he, if_pos h]; rw [max_eq_left (by linarith)]; exact hδ1 j h
    · simp only [hu, he, if_neg h]
      exact mul_nonneg (by linarith) (le_max_right _ _)
  have huc : ∀ j, u j ≤ ∑ i, c i j * ((n:ℝ) + 1 - K i) := by
    intro j
    by_cases h : x j < b j
    · simp only [hu, if_pos h]; exact hδ2 j h
    · simp only [hu, if_neg h]
      exact sum_nonneg fun i _ => mul_nonneg (hc1 i j).1 (hKpos i).le
  have hef : ∑ j, e j = ∑ j, f j := by
    have h1 : ∀ j, e j - f j = b j - x j := by
      intro j; simp only [he, hf]
      rcases le_total (b j) (x j) with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have h2 : ∑ j, (e j - f j) = 0 := by
      simp only [h1]; rw [sum_sub_distrib, hbsum, hxs.2]; ring
    rw [sum_sub_distrib] at h2; linarith
  have hsumc : ∑ j, ∑ i, c i j * ((n:ℝ) + 1 - K i) = ∑ i, ((n:ℝ) + 1 - K i) / n := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, hc2 i]; ring
  have hwx : ∑ i, ((n:ℝ) + 1 - K i) / n ≤ welfare P x := by
    rw [welfare_eq_sum_layers]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun k hk => hA k (mem_Icc.1 hk).1 (mem_Icc.1 hk).2)
    rw [← sum_div, ← sum_div]
    congr 1
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have e1 : (Icc 1 n).filter (fun k => K i ≤ k) = Icc (K i) n := by
      ext k; simp only [mem_filter, mem_Icc]; have := hK i; omega
    rw [e1, Nat.card_Icc, Nat.cast_sub (by have := hK i; omega)]; push_cast; ring
  have hdiff : welfare P b - welfare P x = ∑ j, δ j := by
    rw [welfare_eq, welfare_eq, ← sum_sub_distrib]
  have hU : ∑ j, u j ≤ welfare P x := by
    calc ∑ j, u j ≤ ∑ j, ∑ i, c i j * ((n:ℝ) + 1 - K i) := sum_le_sum fun j _ => huc j
      _ = _ := hsumc
      _ ≤ _ := hwx
  have hUe : ∑ j, u j ≤ ((n:ℝ) - 1) * ∑ j, e j := by
    rw [mul_sum]; exact sum_le_sum fun j _ => hue j
  have hδsum : ∑ j, δ j ≤ ∑ j, u j - ∑ j, f j := by
    rw [← sum_sub_distrib]; exact sum_le_sum fun j _ => hδu j
  have hr : (1:ℝ) ≤ (n:ℝ) - 1 := by linarith
  have hr0 : (0:ℝ) < (n:ℝ) - 1 := by linarith
  have hEge : (∑ j, u j) / ((n:ℝ) - 1) ≤ ∑ j, e j := by
    rw [div_le_iff₀ hr0]; linarith
  have hc : (0:ℝ) ≤ 1 - 1 / ((n:ℝ) - 1) := by
    rw [sub_nonneg, div_le_one hr0]; exact hr
  have key : (∑ j, u j) * (1 - 1 / ((n:ℝ) - 1)) ≤ welfare P x * (1 - 1 / ((n:ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right hU hc
  have e2 : (∑ j, u j) * (1 - 1 / ((n:ℝ) - 1)) = ∑ j, u j - (∑ j, u j) / ((n:ℝ) - 1) := by ring
  nlinarith
end BudgetWelfare.T5
open BudgetWelfare in
theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (P : Profile n m) (a : Fin m → ℝ) (ha : IsDecomposable P a) :
    welfare P a ≤ (2 - 1 / ((n : ℝ) - 1)) * welfare P (greedyDecomp P) :=
  BudgetWelfare.T5.main n m hn hm P a ha
