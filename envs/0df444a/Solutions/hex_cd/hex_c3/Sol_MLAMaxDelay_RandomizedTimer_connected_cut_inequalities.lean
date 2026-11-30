-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.connected_cut_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:45:52.450153+00:00
-- url     : https://prove2.me/submissions/74e1cbf0-7d6f-4476-b331-65cdec3d3d5b

import Theorems.hex_bd.hex_58.Thm_MLAMaxDelay_RandomizedTimer_rc_intervalD_partition
import Theorems.hex_6d.hex_75.Thm_MLAMaxDelay_RandomizedTimer_coverage_properties

open MLAMaxDelay.RandomizedTimer

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace RC_CUT

variable {V : Type} [Fintype V] [DecidableEq V]

lemma mem_drop_take {α : Type} (l : List α) (i n : ℕ) (x : α) :
    x ∈ (l.drop i).take n ↔ ∃ m, i ≤ m ∧ m < i + n ∧ l[m]? = some x := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨m, hm⟩
    rw [List.getElem?_take] at hm
    split_ifs at hm with h
    rw [List.getElem?_drop] at hm
    exact ⟨i + m, by omega, by omega, hm⟩
  · rintro ⟨m, h1, h2, hm⟩
    refine ⟨m - i, ?_⟩
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1]
    exact hm

lemma mem_intervalRequests (I : Input V) (i j : ℕ) (r : ℕ) :
    r ∈ intervalRequests I i j ↔
      r ∈ I.requests ∧ ∃ m, i ≤ m ∧ m < j ∧ (epochs I)[m]? = some (I.arrival r) := by
  classical
  unfold intervalRequests
  rw [Finset.mem_filter, mem_drop_take]
  constructor
  · rintro ⟨h, m, h1, h2, h3⟩; exact ⟨h, m, h1, by omega, h3⟩
  · rintro ⟨h, m, h1, h2, h3⟩; exact ⟨h, m, h1, by omega, h3⟩

lemma epochs_idx_inj (I : Input V) {m m' : ℕ} {x : ℝ}
    (h : (epochs I)[m]? = some x) (h' : (epochs I)[m']? = some x) : m = m' := by
  have hnd : (epochs I).Nodup := Finset.sort_nodup _ _
  rw [List.getElem?_eq_some_iff] at h h'
  obtain ⟨hm, hx⟩ := h
  obtain ⟨hm', hx'⟩ := h'
  exact (List.Nodup.getElem_inj_iff hnd).1 (hx.trans hx'.symm)

lemma iR_union (I : Input V) {i k q j : ℕ} (hik : i ≤ k) (hkq : k ≤ q) (hqj : q ≤ j) :
    intervalRequests I i q ∪ intervalRequests I k j = intervalRequests I i j := by
  ext r
  simp only [Finset.mem_union, mem_intervalRequests]
  constructor
  · rintro (⟨h, m, h1, h2, h3⟩ | ⟨h, m, h1, h2, h3⟩)
    · exact ⟨h, m, h1, by omega, h3⟩
    · exact ⟨h, m, by omega, h2, h3⟩
  · rintro ⟨h, m, h1, h2, h3⟩
    by_cases hm : m < q
    · exact Or.inl ⟨h, m, h1, hm, h3⟩
    · exact Or.inr ⟨h, m, by omega, h2, h3⟩

lemma iR_inter (I : Input V) {i k q j : ℕ} (hik : i ≤ k) (hkq : k ≤ q) (hqj : q ≤ j) :
    intervalRequests I i q ∩ intervalRequests I k j = intervalRequests I k q := by
  ext r
  simp only [Finset.mem_inter, mem_intervalRequests]
  constructor
  · rintro ⟨⟨h, m, h1, h2, h3⟩, ⟨-, m', h1', h2', h3'⟩⟩
    have := epochs_idx_inj I h3 h3'
    subst this
    exact ⟨h, m, h1', h2, h3⟩
  · rintro ⟨h, m, h1, h2, h3⟩
    exact ⟨⟨h, m, by omega, h2, h3⟩, ⟨h, m, h1, by omega, h3⟩⟩

lemma iR_mono (I : Input V) {p k q : ℕ} (hpk : p ≤ k) :
    intervalRequests I k q ⊆ intervalRequests I p q := by
  intro r
  simp only [mem_intervalRequests]
  rintro ⟨h, m, h1, h2, h3⟩
  exact ⟨h, m, by omega, h2, h3⟩

lemma iR_self (I : Input V) (i : ℕ) : intervalRequests I i i = ∅ := by
  ext r
  simp only [mem_intervalRequests, Finset.notMem_empty, iff_false]
  rintro ⟨-, m, h1, h2, -⟩
  omega

lemma C_self (T : WeightedTree V) (I : Input V) (i : ℕ) : intervalC T I i i = 0 := by
  unfold intervalC
  rw [iR_self]
  exact (coverage_properties T I).1

lemma C_sub (T : WeightedTree V) (I : Input V) {i k q j : ℕ} (hik : i ≤ k) (hkq : k ≤ q)
    (hqj : q ≤ j) :
    intervalC T I i j + intervalC T I k q ≤ intervalC T I i q + intervalC T I k j := by
  unfold intervalC
  have := (coverage_properties T I).2.2.2.2.2.1 (intervalRequests I i q) (intervalRequests I k j)
  rwa [iR_union I hik hkq hqj, iR_inter I hik hkq hqj] at this

lemma C_add (T : WeightedTree V) (I : Input V) {i p q : ℕ} (hip : i ≤ p) (hpq : p ≤ q) :
    intervalC T I i q ≤ intervalC T I i p + intervalC T I p q := by
  unfold intervalC
  have := (coverage_properties T I).2.2.2.1 (intervalRequests I i p) (intervalRequests I p q)
  rwa [iR_union I hip le_rfl hpq] at this

lemma C_mono (T : WeightedTree V) (I : Input V) {p k q : ℕ} (hpk : p ≤ k) :
    intervalC T I k q ≤ intervalC T I p q := by
  unfold intervalC
  exact (coverage_properties T I).2.2.1 _ _ (iR_mono I hpk)

lemma C_nonneg (T : WeightedTree V) (I : Input V) (i j : ℕ) : 0 ≤ intervalC T I i j :=
  (coverage_properties T I).2.1 _

lemma part_le : ∀ (L : List EpochBlock) (i j : ℕ), PartitionsInterval i j L → i ≤ j
  | [], i, j, h => by simp only [PartitionsInterval] at h; omega
  | b :: rest, i, j, h => by
    simp only [PartitionsInterval] at h
    omega

lemma part_nil {i : ℕ} : ∀ (L : List EpochBlock), PartitionsInterval i i L → L = []
  | [], _ => rfl
  | b :: rest, h => by
    simp only [PartitionsInterval] at h
    have := part_le rest _ _ h.2.2.2
    omega

lemma decomp : ∀ (L : List EpochBlock) (i j k : ℕ), PartitionsInterval i j L → i ≤ k → k < j →
    ∃ L1 p q L2, L = L1 ++ (p, q) :: L2 ∧ PartitionsInterval i p L1 ∧ p ≤ k ∧ k < q ∧
      PartitionsInterval q j L2
  | [], i, j, k, h, hik, hkj => by simp only [PartitionsInterval] at h; omega
  | b :: rest, i, j, k, h, hik, hkj => by
    simp only [PartitionsInterval] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    by_cases hk : k < b.2
    · refine ⟨[], b.1, b.2, rest, by simp, ?_, by omega, hk, h4⟩
      simp only [PartitionsInterval]; omega
    · obtain ⟨L1, p, q, L2, hL, hp1, hp2, hp3, hp4⟩ := decomp rest b.2 j k h4 (by omega) hkj
      refine ⟨b :: L1, p, q, L2, by simp [hL], ?_, hp2, hp3, hp4⟩
      simp only [PartitionsInterval]
      exact ⟨h1, h2, part_le _ _ _ hp1, hp1⟩

noncomputable def pc (T : WeightedTree V) (I : Input V) (b : EpochBlock) : ℝ :=
  intervalC T I b.1 b.2 + epochTime I (b.2-1) - epochTime I b.1

lemma D_le (T : WeightedTree V) (I : Input V) {i j : ℕ} (hjn : j ≤ (epochs I).length)
    (L : List EpochBlock) (hL : PartitionsInterval i j L) :
    intervalD T I i j ≤ (L.map (pc T I)).sum :=
  (rc_intervalD_partition T I i j (part_le _ _ _ hL) hjn).1 L hL

lemma D_opt (T : WeightedTree V) (I : Input V) {i j : ℕ} (hij : i ≤ j)
    (hjn : j ≤ (epochs I).length) :
    ∃ L, PartitionsInterval i j L ∧ intervalD T I i j = (L.map (pc T I)).sum :=
  (rc_intervalD_partition T I i j hij hjn).2

lemma D_self (T : WeightedTree V) (I : Input V) {i : ℕ} (hin : i ≤ (epochs I).length) :
    intervalD T I i i = 0 := by
  obtain ⟨L, hL, hD⟩ := D_opt T I le_rfl hin
  rw [part_nil L hL] at hD
  simpa using hD

lemma H_self (T : WeightedTree V) (I : Input V) (θ : ℝ) {i : ℕ} (hin : i ≤ (epochs I).length) :
    intervalH T I θ i i = 0 := by
  unfold intervalH
  rw [D_self T I hin, C_self]; ring

/-- Inequality (14). -/
lemma key (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {i k j : ℕ} (hik : i ≤ k) (hkj : k < j) (hjn : j ≤ (epochs I).length) :
    ∃ p, i ≤ p ∧ p ≤ k ∧
      intervalH T I θ i p + epochTime I k - epochTime I p ≤
        intervalH T I θ i j - intervalH T I θ k j := by
  obtain ⟨L, hL, hD⟩ := D_opt T I (i := i) (j := j) (by omega) hjn
  obtain ⟨L1, p, q, L2, rfl, hL1, hpk, hkq, hL2⟩ := decomp L i j k hL hik hkj
  have hip := part_le _ _ _ hL1
  have hqj := part_le _ _ _ hL2
  refine ⟨p, hip, hpk, ?_⟩
  have h1 : intervalD T I i p ≤ (L1.map (pc T I)).sum := D_le T I (by omega) L1 hL1
  have h2 : intervalD T I k j ≤ ((⟨k, q⟩ :: L2 : List EpochBlock).map (pc T I)).sum := by
    apply D_le T I hjn
    exact ⟨rfl, hkq, hqj, hL2⟩
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hD h2
  simp only [pc] at hD h2
  have hs := C_sub T I (i := i) (k := k) (q := q) (j := j) (by omega) (by omega) hqj
  have ha := C_add T I (i := i) (p := p) (q := q) hip (by omega)
  have hm := C_mono T I (p := p) (k := k) (q := q) hpk
  have e1 : (1 - θ) * (intervalC T I i j - intervalC T I k j) ≤
      (1 - θ) * (intervalC T I i p + intervalC T I p q - intervalC T I k q) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e2 : 0 ≤ θ * (intervalC T I p q - intervalC T I k q) :=
    mul_nonneg hθ0 (by linarith)
  unfold intervalH
  nlinarith

lemma part_i (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {i j : ℕ} (hjn : j ≤ (epochs I).length) (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (hc : Connected T I θ i (k+1)) :
    epochTime I k - epochTime I i + intervalH T I θ k j ≤ intervalH T I θ i j := by
  obtain ⟨p, hip, hpk, hp⟩ := key T I θ hθ0 hθ1 hik hkj hjn
  rcases Nat.eq_or_lt_of_le hip with h | h
  · subst h
    rw [H_self T I θ (by omega)] at hp
    linarith
  · have := hc p (Finset.mem_Ioo.2 ⟨h, by omega⟩)
    linarith

lemma part_ii (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {i j : ℕ} (hjn : j ≤ (epochs I).length) (k : ℕ) (hik : i < k) (hkj : k < j)
    (hc : Connected T I θ i k) (hcut : intervalH T I θ i k ≤ epochTime I k - epochTime I i) :
    intervalH T I θ i k + intervalH T I θ k j ≤ intervalH T I θ i j := by
  obtain ⟨p, hip, hpk, hp⟩ := key T I θ hθ0 hθ1 hik.le hkj hjn
  rcases Nat.eq_or_lt_of_le hpk with h | h
  · subst h; linarith
  rcases Nat.eq_or_lt_of_le hip with h' | h'
  · subst h'
    rw [H_self T I θ (by omega)] at hp
    linarith
  · have := hc p (Finset.mem_Ioo.2 ⟨h', h⟩)
    linarith

lemma part_iii (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∀ (P : List EpochBlock) (i j : ℕ), j ≤ (epochs I).length → WeaklyGreedy T I θ i j P →
      (P.map (fun b => intervalH T I θ b.1 b.2)).sum ≤ intervalH T I θ i j
  | [], i, j, hjn, hP => by
    obtain ⟨h1, -, -⟩ := hP
    simp only [PartitionsInterval] at h1
    subst h1
    simp [H_self T I θ hjn]
  | [b], i, j, hjn, hP => by
    obtain ⟨h1, -, -⟩ := hP
    simp only [PartitionsInterval] at h1
    obtain ⟨h1, -, -, h4⟩ := h1
    try simp only [PartitionsInterval] at h4
    subst h1; subst h4
    simp
  | b :: c :: rest, i, j, hjn, hP => by
    obtain ⟨h1, h2, h3⟩ := hP
    have hpart := h1
    simp only [PartitionsInterval] at h1
    obtain ⟨hb1, hb2, hb3, h4⟩ := h1
    have h4' := h4
    try simp only [PartitionsInterval] at h4'
    obtain ⟨hc1, hc2, hc3, -⟩ := h4'
    simp only [WeakCuts] at h3
    obtain ⟨hcut, hrest⟩ := h3
    have ih := part_iii T I θ hθ0 hθ1 (c :: rest) b.2 j hjn
      ⟨h4, fun x hx => h2 x (List.mem_cons_of_mem _ hx), hrest⟩
    have hconn := h2 b List.mem_cons_self
    rw [hb1] at hconn hcut
    rw [hc1] at hcut
    have := part_ii T I θ hθ0 hθ1 hjn b.2 (by omega) (by omega) hconn hcut
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [hb1]
    linarith

end RC_CUT

open RC_CUT in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (i j : ℕ) (hij : i < j) (hjn : j ≤ (epochs I).length) :
    (∀ k : ℕ, i ≤ k → k < j → Connected T I θ i (k+1) →
      epochTime I k - epochTime I i + intervalH T I θ k j ≤ intervalH T I θ i j) ∧
    (∀ k : ℕ, i < k → k < j → Connected T I θ i k →
      intervalH T I θ i k ≤ epochTime I k - epochTime I i →
      intervalH T I θ i k + intervalH T I θ k j ≤ intervalH T I θ i j) ∧
    (∀ P : List EpochBlock, WeaklyGreedy T I θ i j P →
      (P.map (fun b => intervalH T I θ b.1 b.2)).sum ≤ intervalH T I θ i j) :=
  ⟨fun k hik hkj hc => part_i T I θ hθ0 hθ1 hjn k hik hkj hc,
   fun k hik hkj hc hcut => part_ii T I θ hθ0 hθ1 hjn k hik hkj hc hcut,
   fun P hP => part_iii T I θ hθ0 hθ1 P i j hjn hP⟩
