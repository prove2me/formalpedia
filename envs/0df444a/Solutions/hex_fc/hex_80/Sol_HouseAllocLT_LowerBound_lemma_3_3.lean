-- Prove2me | solution 1 for HouseAllocLT.LowerBound.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:57:51.935144+00:00
-- url     : https://prove2.me/submissions/c01613e1-f313-478b-9949-7825171b0738

import Theorems.hex_79.hex_6c.Thm_HouseAllocLT_LowerBound_deficiency_mean_bound

open scoped BigOperators
open Classical

namespace HouseAllocLT.LowerBound.Aux33
open HouseAllocLT.LowerBound

variable {n : ℕ}

lemma mem_classes (q a : Fin n) (j : ℕ) :
    a ∈ (prefixList q).classes j ↔ a.val = j ∧ j ≤ q.val := by
  simp [prefixList]

lemma length_eq (q : Fin n) : (prefixList q).length = q.val + 1 := rfl

lemma acc_iff (q a : Fin n) : Acceptable (prefixList q) a ↔ a.val ≤ q.val := by
  unfold Acceptable
  constructor
  · rintro ⟨j, -, ha⟩
    rw [mem_classes] at ha
    omega
  · intro h
    exact ⟨a.val, by rw [length_eq]; omega, (mem_classes q a a.val).2 ⟨rfl, h⟩⟩

lemma feas_iff (ℓ : Fin n → Fin n) (μ : Assignment n n) :
    Feasible (prefixProfile ℓ) μ ↔
      (∀ e ∈ μ, e.2.val ≤ (ℓ e.1).val) ∧ (∀ e ∈ μ, ∀ e' ∈ μ, e.1 = e'.1 → e = e') ∧
        (∀ e ∈ μ, ∀ e' ∈ μ, e.2 = e'.2 → e = e') := by
  simp only [Feasible, TwoStageMatch.IsMatching, prefixProfile, acc_iff, Finset.mem_univ, and_true]

lemma rc_eq (ℓ : Fin n → Fin n) (μ : Assignment n n) (hμ : Feasible (prefixProfile ℓ) μ)
    (j : ℕ) : rankCount (prefixProfile ℓ) μ j = (μ.filter (fun e => e.2.val = j)).card := by
  have hf := ((feas_iff ℓ μ).1 hμ).1
  unfold rankCount
  congr 1
  apply Finset.filter_congr
  intro e he
  simp only [prefixProfile]
  rw [mem_classes]
  have := hf e he
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, by omega⟩

lemma rc_le_one (ℓ : Fin n → Fin n) (μ : Assignment n n) (hμ : Feasible (prefixProfile ℓ) μ)
    (j : ℕ) : rankCount (prefixProfile ℓ) μ j ≤ 1 := by
  rw [rc_eq ℓ μ hμ]
  have hinj := ((feas_iff ℓ μ).1 hμ).2.2
  apply Finset.card_le_one.2
  intro e he e' he'
  rw [Finset.mem_filter] at he he'
  exact hinj e he.1 e' he'.1 (Fin.ext (he.2.trans he'.2.symm))

lemma card_eq_sum (ℓ : Fin n → Fin n) (μ : Assignment n n) (hμ : Feasible (prefixProfile ℓ) μ) :
    μ.card = ∑ j ∈ Finset.range n, rankCount (prefixProfile ℓ) μ j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e.2.val) (t := Finset.range n)]
  · exact Finset.sum_congr rfl (fun j _ => (rc_eq ℓ μ hμ j).symm)
  · intro e _
    exact Finset.mem_range.2 e.2.isLt

lemma rankLength_le (ℓ : Fin n → Fin n) : rankLength (prefixProfile ℓ) ≤ n := by
  unfold rankLength
  apply Finset.sup_le
  intro i _
  show (ℓ i).val + 1 ≤ n
  exact (ℓ i).isLt

lemma rc_zero_of_ge (ℓ : Fin n → Fin n) (μ : Assignment n n) (hμ : Feasible (prefixProfile ℓ) μ)
    (j : ℕ) (hj : rankLength (prefixProfile ℓ) ≤ j) : rankCount (prefixProfile ℓ) μ j = 0 := by
  rw [rc_eq ℓ μ hμ, Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro e he
  rw [Finset.mem_filter] at he
  have h1 := ((feas_iff ℓ μ).1 hμ).1 e he.1
  have h2 : (prefixProfile ℓ e.1).length ≤ rankLength (prefixProfile ℓ) :=
    Finset.le_sup (f := fun i => (prefixProfile ℓ i).length) (Finset.mem_univ e.1)
  have h3 : (prefixProfile ℓ e.1).length = (ℓ e.1).val + 1 := rfl
  omega

lemma Z_le (ℓ : Fin n → Fin n) (h : ℕ) : Z ℓ h ≤ n := by
  unfold Z
  calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma def_le (ℓ : Fin n → Fin n) : deficiency ℓ ≤ n := by
  unfold deficiency
  apply Finset.sup_le
  intro h _
  have := Z_le ℓ h
  omega

lemma le_def (ℓ : Fin n → Fin n) (h : ℕ) (hh : h ≤ n) : Z ℓ h - h ≤ deficiency ℓ :=
  Finset.le_sup (f := fun h => Z ℓ h - h) (Finset.mem_range.2 (by omega))

lemma card_bound_h (ℓ : Fin n → Fin n) (μ : Assignment n n) (hμ : Feasible (prefixProfile ℓ) μ)
    (h : ℕ) : μ.card + Z ℓ h ≤ n + h := by
  obtain ⟨hacc, hag, hob⟩ := (feas_iff ℓ μ).1 hμ
  set S := (Finset.univ : Finset (Fin n)).filter (fun i => (ℓ i).val + 1 ≤ h)
  set T := (Finset.univ : Finset (Fin n)).filter (fun i => ¬ ((ℓ i).val + 1 ≤ h))
  have hST : S.card + T.card = n := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  have hZ : Z ℓ h = S.card := rfl
  have hA : (μ.filter (fun e => (ℓ e.1).val + 1 ≤ h)).card ≤ h := by
    have := Finset.card_le_card_of_injOn (fun e : Fin n × Fin n => e.2.val)
      (s := μ.filter (fun e => (ℓ e.1).val + 1 ≤ h)) (t := Finset.range h)
      (by
        intro e he
        rw [Finset.mem_coe, Finset.mem_filter] at he
        have := hacc e he.1
        simp only [Finset.mem_coe, Finset.mem_range]
        omega)
      (by
        intro e he e' he' hee
        rw [Finset.mem_coe, Finset.mem_filter] at he he'
        exact hob e he.1 e' he'.1 (Fin.ext hee))
    simpa using this
  have hB : (μ.filter (fun e => ¬ ((ℓ e.1).val + 1 ≤ h))).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun e : Fin n × Fin n => e.1)
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he.2
    · intro e he e' he' hee
      rw [Finset.mem_coe, Finset.mem_filter] at he he'
      exact hag e he.1 e' he'.1 hee
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := μ) (fun e : Fin n × Fin n => (ℓ e.1).val + 1 ≤ h)
  omega

lemma card_le (ℓ : Fin n → Fin n) (μ : Assignment n n) (hμ : Feasible (prefixProfile ℓ) μ) :
    μ.card ≤ n - deficiency ℓ := by
  have h0 := card_bound_h ℓ μ hμ 0
  have hd : deficiency ℓ ≤ n - μ.card := by
    unfold deficiency
    apply Finset.sup_le
    intro h _
    have := card_bound_h ℓ μ hμ h
    show Z ℓ h - h ≤ n - μ.card
    omega
  omega

/-! The construction. -/

def key (ℓ : Fin n → Fin n) (i : Fin n) : ℕ := (ℓ i).val * n + i.val

lemma key_lt_of_lt (ℓ : Fin n → Fin n) (i j : Fin n) (h : (ℓ i).val < (ℓ j).val) :
    key ℓ i < key ℓ j := by
  unfold key
  have h1 : (ℓ i).val * n + i.val < ((ℓ i).val + 1) * n := by
    rw [add_mul, one_mul]; have := i.isLt; omega
  have h2 : ((ℓ i).val + 1) * n ≤ (ℓ j).val * n := Nat.mul_le_mul_right n h
  omega

lemma key_inj (ℓ : Fin n → Fin n) (i j : Fin n) (h : key ℓ i = key ℓ j) : i = j := by
  rcases lt_trichotomy (ℓ i).val (ℓ j).val with hl | he | hg
  · exact absurd h (key_lt_of_lt ℓ i j hl).ne
  · unfold key at h
    rw [he] at h
    exact Fin.ext (by omega)
  · exact absurd h (key_lt_of_lt ℓ j i hg).ne'

lemma le_of_key_lt (ℓ : Fin n → Fin n) (k i : Fin n) (h : key ℓ k < key ℓ i) :
    (ℓ k).val ≤ (ℓ i).val := by
  by_contra hc
  exact absurd h (not_lt.2 (key_lt_of_lt ℓ i k (by omega)).le)

def pos (ℓ : Fin n → Fin n) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun k => key ℓ k < key ℓ i)).card

lemma pos_lt (ℓ : Fin n → Fin n) (i : Fin n) : pos ℓ i < n := by
  unfold pos
  have : ((Finset.univ : Finset (Fin n)).filter (fun k => key ℓ k < key ℓ i)) ⊂ Finset.univ :=
    Finset.filter_ssubset.2 ⟨i, Finset.mem_univ _, lt_irrefl _⟩
  have := Finset.card_lt_card this
  simpa using this

lemma pos_lt_of_key_lt (ℓ : Fin n → Fin n) (i j : Fin n) (h : key ℓ i < key ℓ j) :
    pos ℓ i < pos ℓ j := by
  unfold pos
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, ?_, ?_⟩
    · simp [h]
    · simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.trans h

lemma pos_inj (ℓ : Fin n → Fin n) (i j : Fin n) (h : pos ℓ i = pos ℓ j) : i = j := by
  by_contra hne
  have hk : key ℓ i ≠ key ℓ j := fun hk => hne (key_inj ℓ i j hk)
  rcases lt_or_gt_of_ne hk with hl | hg
  · exact absurd h (pos_lt_of_key_lt ℓ i j hl).ne
  · exact absurd h (pos_lt_of_key_lt ℓ j i hg).ne'

lemma pos_surj (ℓ : Fin n → Fin n) (p : ℕ) (hp : p < n) : ∃ i, pos ℓ i = p := by
  let f : Fin n → Fin n := fun i => ⟨pos ℓ i, pos_lt ℓ i⟩
  have hf : Function.Injective f := fun i j h => pos_inj ℓ i j (congrArg Fin.val h)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hf ⟨p, hp⟩
  exact ⟨i, congrArg Fin.val hi⟩

lemma pos_le (ℓ : Fin n → Fin n) (i : Fin n) : pos ℓ i ≤ deficiency ℓ + (ℓ i).val := by
  have hsub : insert i ((Finset.univ : Finset (Fin n)).filter (fun k => key ℓ k < key ℓ i)) ⊆
      (Finset.univ : Finset (Fin n)).filter (fun k => (ℓ k).val + 1 ≤ (ℓ i).val + 1) := by
    intro k hk
    rw [Finset.mem_insert] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hk
    · exact le_rfl
    · have := le_of_key_lt ℓ k i hk; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp)] at hcard
  have hZ : Z ℓ ((ℓ i).val + 1) = ((Finset.univ : Finset (Fin n)).filter
      (fun k => (ℓ k).val + 1 ≤ (ℓ i).val + 1)).card := rfl
  have := le_def ℓ ((ℓ i).val + 1) (ℓ i).isLt
  have hpos : pos ℓ i = ((Finset.univ : Finset (Fin n)).filter
      (fun k => key ℓ k < key ℓ i)).card := rfl
  omega

def nu (ℓ : Fin n → Fin n) : Assignment n n :=
  (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => deficiency ℓ ≤ pos ℓ e.1 ∧ e.2.val = pos ℓ e.1 - deficiency ℓ)

lemma nu_feas (ℓ : Fin n → Fin n) : Feasible (prefixProfile ℓ) (nu ℓ) := by
  rw [feas_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp only [nu, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have := pos_le ℓ e.1
    omega
  · intro e he e' he' h
    simp only [nu, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    rw [h] at he
    exact Prod.ext h (Fin.ext (he.2.trans he'.2.symm))
  · intro e he e' he' h
    simp only [nu, Finset.mem_filter, Finset.mem_univ, true_and] at he he'
    have hv : (e.2).val = (e'.2).val := by rw [h]
    have hp : pos ℓ e.1 = pos ℓ e'.1 := by omega
    exact Prod.ext (pos_inj ℓ _ _ hp) h

lemma nu_rc (ℓ : Fin n → Fin n) (j : ℕ) :
    rankCount (prefixProfile ℓ) (nu ℓ) j = if j < n - deficiency ℓ then 1 else 0 := by
  rw [rc_eq ℓ _ (nu_feas ℓ)]
  have hd := def_le ℓ
  split_ifs with hj
  · obtain ⟨i0, hi0⟩ := pos_surj ℓ (j + deficiency ℓ) (by omega)
    rw [Finset.card_eq_one]
    refine ⟨(i0, ⟨j, by omega⟩), ?_⟩
    ext e
    simp only [nu, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hp : pos ℓ e.1 = pos ℓ i0 := by omega
      exact Prod.ext (pos_inj ℓ _ _ hp) (Fin.ext h3)
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · show deficiency ℓ ≤ pos ℓ i0
        omega
      · show j = pos ℓ i0 - deficiency ℓ
        omega
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    simp only [nu, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have := pos_lt ℓ e.1
    omega

lemma sum_ite_lt (k : ℕ) (hk : k ≤ n) :
    ∑ j ∈ Finset.range n, (if j < k then 1 else 0) = k := by
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun j => j < k) = Finset.range k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp [this]

lemma nu_card (ℓ : Fin n → Fin n) : (nu ℓ).card = n - deficiency ℓ := by
  rw [card_eq_sum ℓ _ (nu_feas ℓ)]
  simp_rw [nu_rc]
  exact sum_ite_lt _ (Nat.sub_le _ _)

lemma mem_feasibleMatchings' (ℓ : Fin n → Fin n) (μ : Assignment n n) :
    μ ∈ feasibleMatchings (prefixProfile ℓ) ↔ Feasible (prefixProfile ℓ) μ := by
  simp [feasibleMatchings, TwoStageMatch.matchings, Feasible]

lemma maxSize_eq (ℓ : Fin n → Fin n) : maximumSize (prefixProfile ℓ) = n - deficiency ℓ := by
  unfold maximumSize
  apply le_antisymm
  · apply Finset.sup_le
    intro μ hμ
    exact card_le ℓ μ ((mem_feasibleMatchings' ℓ μ).1 hμ)
  · rw [← nu_card ℓ]
    exact Finset.le_sup (f := Finset.card) ((mem_feasibleMatchings' ℓ _).2 (nu_feas ℓ))

lemma rm_rc (ℓ : Fin n → Fin n) (μ : Assignment n n) (hμ : RankMaximal (prefixProfile ℓ) μ)
    (j : ℕ) (hj : j < n) :
    rankCount (prefixProfile ℓ) μ j = rankCount (prefixProfile ℓ) (nu ℓ) j := by
  have hfe := hμ.1
  have hlex := hμ.2 (nu ℓ) (nu_feas ℓ)
  have hd := def_le ℓ
  have hrl := rankLength_le ℓ
  rcases hlex with hall | ⟨k, hkr, hlt, hpre⟩
  · by_cases hjr : j < rankLength (prefixProfile ℓ)
    · exact hall j hjr
    · rw [rc_zero_of_ge ℓ μ hfe j (by omega), rc_zero_of_ge ℓ _ (nu_feas ℓ) j (by omega)]
  · exfalso
    have h1 := rc_le_one ℓ μ hfe k
    rw [nu_rc] at hlt
    have hk : ¬ k < n - deficiency ℓ := by
      intro hk; rw [if_pos hk] at hlt; omega
    rw [if_neg hk] at hlt
    have hcard := card_le ℓ μ hfe
    rw [card_eq_sum ℓ μ hfe] at hcard
    have hsub : insert k (Finset.range (n - deficiency ℓ)) ⊆ Finset.range n := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_range] at hx
      rw [Finset.mem_range]; omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x => rankCount (prefixProfile ℓ) μ x) hsub
    rw [Finset.sum_insert (by rw [Finset.mem_range]; exact hk)] at hle
    have hpre' : ∑ x ∈ Finset.range (n - deficiency ℓ), rankCount (prefixProfile ℓ) μ x =
        n - deficiency ℓ := by
      rw [Finset.sum_congr rfl (g := fun x => if x < n - deficiency ℓ then 1 else 0)]
      · exact sum_ite_lt (n := n - deficiency ℓ) _ le_rfl
      · intro x hx
        rw [Finset.mem_range] at hx
        rw [hpre x (by omega), nu_rc]
    omega

lemma part_a (ℓ : Fin n → Fin n) (μ : Assignment n n) (hμ : RankMaximal (prefixProfile ℓ) μ) :
    μ.card = n - deficiency ℓ ∧
      ∀ j : Fin n, rankCount (prefixProfile ℓ) μ j.val =
        if j.val < n - deficiency ℓ then 1 else 0 := by
  refine ⟨?_, fun j => by rw [rm_rc ℓ μ hμ j.val j.isLt, nu_rc]⟩
  rw [card_eq_sum ℓ μ hμ.1, ← nu_card ℓ, card_eq_sum ℓ _ (nu_feas ℓ)]
  exact Finset.sum_congr rfl (fun j hj => rm_rc ℓ μ hμ j (Finset.mem_range.1 hj))

lemma avg_max (hn : 1 ≤ n) :
    profileAverage (fun ℓ : Fin n → Fin n => (maximumSize (prefixProfile ℓ) : ℝ)) =
      (n : ℝ) - profileAverage (fun ℓ : Fin n → Fin n => (deficiency ℓ : ℝ)) := by
  have hfun : (fun ℓ : Fin n → Fin n => (maximumSize (prefixProfile ℓ) : ℝ)) =
      fun ℓ => (n : ℝ) - (deficiency ℓ : ℝ) := by
    funext ℓ
    rw [maxSize_eq, Nat.cast_sub (def_le ℓ)]
  rw [hfun]
  unfold profileAverage
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (n : ℝ) ^ n := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  push_cast
  field_simp

end HouseAllocLT.LowerBound.Aux33

open HouseAllocLT.LowerBound HouseAllocLT.LowerBound.Aux33 in
theorem solution {n : ℕ} (hn : 1 ≤ n) :
    (∀ (ℓ : Fin n → Fin n) (μ : Assignment n n), RankMaximal (prefixProfile ℓ) μ →
      μ.card = n - deficiency ℓ ∧
      ∀ j : Fin n, rankCount (prefixProfile ℓ) μ j.val =
        if j.val < n - deficiency ℓ then 1 else 0) ∧
    profileAverage (fun ℓ : Fin n → Fin n => (deficiency ℓ : ℝ)) ≤ deviationBound n ∧
    (n : ℝ) - deviationBound n ≤
      profileAverage (fun ℓ : Fin n → Fin n => (maximumSize (prefixProfile ℓ) : ℝ)) ∧
    (∀ ℓ : Fin n → Fin n, maximumSize (prefixProfile ℓ) = n - deficiency ℓ) := by
  have hb := deficiency_mean_bound hn
  refine ⟨part_a, hb, ?_, maxSize_eq⟩
  rw [avg_max hn]
  linarith
