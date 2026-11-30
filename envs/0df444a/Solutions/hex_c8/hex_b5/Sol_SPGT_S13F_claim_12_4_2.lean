-- Prove2me | solution 1 for SPGT.S13F.claim_12_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:00.197139+00:00
-- url     : https://prove2.me/submissions/0f3cd706-ae95-425d-b239-ba1167e3703e

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_28.hex_d7.Def_SPGT_S10
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_b4.hex_b4.Def_StrongPerfectGraph_OddPrism_IsBerge
import Definitions.hex_0f.hex_54.Def_StrongPerfectGraph_OddPrism_AppearsIn
import Definitions.hex_56.hex_c2.Def_StrongPerfectGraph_OddPrism_IsPrism
import Definitions.hex_e0.hex_b4.Def_StrongPerfectGraph_OddPrism_IsStaircase
import Definitions.hex_5c.hex_73.Def_StrongPerfectGraph_OddPrism_StaircaseVertexTypes
import Definitions.hex_e3.hex_0a.Def_StrongPerfectGraph_OddPrism_IsOneBreaker
import Definitions.hex_ff.hex_19.Def_StrongPerfectGraph_OddPrism_IsTwoBreaker
import Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
import Theorems.hex_aa.hex_95.Thm_SPGT_S10_lemma_10_4
import Theorems.hex_43.hex_e3.Thm_SPGT_S13_lemma_11_1
import Theorems.hex_73.hex_f6.Thm_SPGT_S13_lemma_11_2
import Theorems.hex_e5.hex_db.Thm_StrongPerfectGraph_OddPrism_banister_rung_odd
import Theorems.hex_94.hex_39.Thm_SPGT_S10_lemma_10_1
import Theorems.hex_f1.hex_e0.Thm_SPGT_S10_lemma_10_2
import Theorems.hex_8b.hex_e4.Thm_SPGT_Tools_lemma_2_1
import Theorems.hex_f9.hex_ca.Thm_SPGT_Tools_lemma_2_10
import Theorems.hex_48.hex_a8.Thm_SPGT_Tools_lemma_2_2
import Theorems.hex_4e.hex_cb.Thm_SPGT_Tools_lemma_3_2
import Theorems.hex_a0.hex_59.Thm_StrongPerfectGraph_OddPrism_no_anticonnected_breaking_set
import Theorems.hex_13.hex_81.Thm_SPGT_Tools_lemma_2_8
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem ip_ne {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) : l ≠ [] := h.1
theorem ip_nodup {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) : l.Nodup := h.2.1
theorem ip_adj_iff {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) : G.Adj l[i] l[j] ↔ (i + 1 = j ∨ j + 1 = i) :=
  h.2.2 ⟨i, hi⟩ ⟨j, hj⟩
theorem ip_reverse {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega
theorem ip_reverse_iff {G : SimpleGraph V} {P : List V} :
    IsInducedPath G P.reverse ↔ IsInducedPath G P :=
  ⟨fun h => by simpa using ip_reverse h, ip_reverse⟩
theorem ip_dropLast {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) (h2 : 2 ≤ l.length) :
    IsInducedPath G l.dropLast := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.dropLast_sublist l), ?_⟩
  · intro h0
    have := congrArg List.length h0
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_dropLast] at hi hj
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa [List.getElem_dropLast] using this
theorem ip_take {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {k : ℕ} (hk : 0 < k) :
    IsInducedPath G (l.take k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · intro h0
    rw [List.take_eq_nil_iff] at h0
    rcases h0 with h0 | h0
    · omega
    · exact hne h0
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa [List.getElem_take] using this
theorem ip_drop {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {k : ℕ}
    (hk : k < l.length) : IsInducedPath G (l.drop k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h0
    have := congrArg List.length h0
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    have := hadj ⟨k + i, by omega⟩ ⟨k + j, by omega⟩
    simp only [List.get_eq_getElem, List.getElem_drop] at this ⊢
    rw [this]; omega
theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) := by
  obtain ⟨hne, hnd, hA⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro x hx z hz
    simp at hz
    subst hz
    rintro rfl
    exact hw hx
  · have key : ∀ i : ℕ, ∀ hi : i < l.length, (G.Adj l[i] w ↔ i + 1 = l.length) := by
      intro i hi
      rw [hadj _ (List.getElem_mem hi), List.getLast?_eq_getElem?]
      constructor
      · intro h
        rw [List.getElem?_eq_getElem (by omega)] at h
        have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
        omega
      · intro h
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        congr 1
        omega
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append, List.length_singleton] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 l.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 l.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · have hj' : j.1 = l.length := by omega
      rw [List.getElem_append_left hil, List.getElem_append_right hjl]
      simp only [hj', Nat.sub_self, List.getElem_singleton]
      rw [key _ hil]
      omega
    · have hi' : i.1 = l.length := by omega
      rw [List.getElem_append_right hil, List.getElem_append_left hjl]
      simp only [hi', Nat.sub_self, List.getElem_singleton]
      rw [G.adj_comm, key _ hjl]
      omega
    · have hi' : i.1 = l.length := by omega
      have hj' : j.1 = l.length := by omega
      rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      simp [hi', hj']
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  obtain ⟨hne, hnd, hA⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, List.nodup_cons.mpr ⟨hw, hnd⟩, ?_⟩
  have key : ∀ i : ℕ, ∀ hi : i < l.length, (G.Adj w l[i] ↔ i = 0) := by
    intro i hi
    rw [hadj _ (List.getElem_mem hi), List.head?_eq_getElem?]
    constructor
    · intro h
      rw [List.getElem?_eq_getElem (by omega)] at h
      have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
      omega
    · intro h
      subst h
      rw [List.getElem?_eq_getElem (by omega)]
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_cons] at hi hj
  simp only [List.get_eq_getElem]
  rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
  · simp
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [key j (by simp at hj; omega)]
    omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, key i (by simp at hi; omega)]
    omega
  · simp only [List.getElem_cons_succ]
    have := hA ⟨i, by simp at hi; omega⟩ ⟨j, by simp at hj; omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_pair {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : IsInducedPath G [x, y] := by
  refine ip_cons (ip_single G y) (by simp [h.ne]) ?_
  intro z hz
  simp at hz
  subst hz
  simp [h]
theorem mem_of_head {l : List V} {x : V} (h : l.head? = some x) : x ∈ l :=
  List.mem_of_mem_head? h
theorem mem_of_last {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h
theorem head_ne_last_of_len {l : List V} (hnd : l.Nodup) (h2 : 2 ≤ l.length)
    {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z) : x ≠ z := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hz
  rintro rfl
  have := (hnd.getElem_inj_iff).mp ((Option.some_inj.mp hx).trans (Option.some_inj.mp hz).symm)
  omega
theorem len_two_of_ne {l : List V} {x z : V} (hx : l.head? = some x) (hz : l.getLast? = some z)
    (hxz : x ≠ z) : 2 ≤ l.length := by
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hx
  · simp at hx hz; exact absurd (hx.symm.trans hz) hxz
  · simp
theorem head_eq_getElem {l : List V} {x : V} (hx : l.head? = some x) (h : 0 < l.length) :
    l[0] = x := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h] at hx
  exact Option.some_inj.mp hx
theorem last_eq_getElem {l : List V} {x : V} (hx : l.getLast? = some x) (h : 0 < l.length) :
    l[l.length - 1] = x := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hx
  exact Option.some_inj.mp hx
theorem exists_index {l : List V} {x : V} (hx : x ∈ l) : ∃ i, ∃ hi : i < l.length, l[i] = x := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, h⟩
theorem idx_inj {l : List V} (hnd : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : l[i] = l[j]) : i = j := (hnd.getElem_inj_iff).mp h
theorem ip_adj_mem {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {x y : V}
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hx : l[i] = x) (hy : l[j] = y) :
    G.Adj x y ↔ (i + 1 = j ∨ j + 1 = i) := by
  subst hx hy; exact ip_adj_iff h hi hj
theorem exists_max_idx (l : List V) (P : V → Prop) (h : ∃ i, ∃ hi : i < l.length, P l[i]) :
    ∃ i, ∃ hi : i < l.length, P l[i] ∧ ∀ t, ∀ ht : t < l.length, i < t → ¬ P l[t] := by
  classical
  let S := (Finset.range l.length).filter (fun t => ∃ ht : t < l.length, P l[t])
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hp⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hp⟩⟩
  obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_filter.mp (S.max'_mem hS)
  refine ⟨S.max' hS, hm2, hm3, fun t ht hlt hp => ?_⟩
  have : t ≤ S.max' hS := S.le_max' t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hp⟩)
  omega
theorem exists_min_idx (l : List V) (P : V → Prop) (h : ∃ i, ∃ hi : i < l.length, P l[i]) :
    ∃ i, ∃ hi : i < l.length, P l[i] ∧ ∀ t, ∀ ht : t < l.length, t < i → ¬ P l[t] := by
  classical
  let S := (Finset.range l.length).filter (fun t => ∃ ht : t < l.length, P l[t])
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hp⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hp⟩⟩
  obtain ⟨hm1, hm2, hm3⟩ := Finset.mem_filter.mp (S.min'_mem hS)
  refine ⟨S.min' hS, hm2, hm3, fun t ht hlt hp => ?_⟩
  have : S.min' hS ≤ t := S.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, ht, hp⟩)
  omega
theorem ip_cons_drop {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {v : V}
    (hv : v ∉ l) {j : ℕ} (hj : j < l.length) (hadj : G.Adj v l[j])
    (hnot : ∀ t, ∀ ht : t < l.length, j < t → ¬ G.Adj v l[t]) :
    IsInducedPath G (v :: l.drop j) := by
  refine ip_cons (ip_drop h hj) (fun hm => hv (List.drop_subset _ _ hm)) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := exists_index hx
  simp only [List.length_drop] at hi
  rw [List.getElem_drop, List.head?_drop, List.getElem?_eq_getElem hj]
  constructor
  · intro ha
    by_cases hi0 : i = 0
    · subst hi0; simp
    · exact absurd ha (hnot (j + i) (by omega) (by omega))
  · intro he
    have := idx_inj (ip_nodup h) (by omega) hj (Option.some_inj.mp he).symm
    have hi0 : i = 0 := by omega
    subst hi0; simpa using hadj
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
section strip
variable {G : SimpleGraph V} {A C B : Set V}
theorem sc_strip (hS : IsStepConnected G A C B) : StrongPerfectGraph.DoubleSplit.IsStrip G A C B :=
  hS.1
theorem sc_dAB (hS : IsStepConnected G A C B) : Disjoint A B := hS.1.1
theorem sc_dAC (hS : IsStepConnected G A C B) : Disjoint A C := hS.1.2.1
theorem sc_dBC (hS : IsStepConnected G A C B) : Disjoint B C := hS.1.2.2.1
theorem sc_Ane (hS : IsStepConnected G A C B) : A.Nonempty := hS.1.2.2.2.1
theorem sc_Bne (hS : IsStepConnected G A C B) : B.Nonempty := hS.1.2.2.2.2.1
theorem step_symm {r₁ r₂ : List V} (h : IsStep G A C B r₁ r₂) : IsStep G A C B r₂ r₁ := by
  obtain ⟨h1, h2, hd, ha⟩ := h
  refine ⟨h2, h1, ?_, ?_⟩
  · intro x hx hx'; exact hd x hx' hx
  · intro x hx y hy
    rw [G.adj_comm, ha y hy x hx]
    tauto
theorem sc_step_of_mem (hS : IsStepConnected G A C B) {v : V} (hv : v ∈ A ∪ B ∪ C) :
    ∃ r₁ r₂, IsStep G A C B r₁ r₂ ∧ v ∈ r₁ := by
  obtain ⟨r₁, r₂, hs, h⟩ := hS.2.1 v hv
  rcases h with h | h
  · exact ⟨r₁, r₂, hs, h⟩
  · exact ⟨r₂, r₁, step_symm hs, h⟩
structure RungData (G : SimpleGraph V) (A C B : Set V) (r : List V) (a b : V) : Prop where
  ip : IsInducedPath G r
  hd : r.head? = some a
  tl : r.getLast? = some b
  ha : a ∈ A
  hb : b ∈ B
  mid : ∀ x ∈ r, x ≠ a → x ≠ b → x ∈ C
theorem rung_data {r : List V} (h : IsRung G A C B r) : ∃ a b, RungData G A C B r a b := by
  obtain ⟨hip, a, b, h1, h2, h3, h4, h5⟩ := h
  exact ⟨a, b, ⟨hip, h1, h2, h3, h4, h5⟩⟩
theorem RungData.isRung {r : List V} {a b : V} (h : RungData G A C B r a b) :
    IsRung G A C B r := ⟨h.ip, a, b, h.hd, h.tl, h.ha, h.hb, h.mid⟩
section rd
variable {r : List V} {a b : V} (h : RungData G A C B r a b)
include h
theorem RungData.mem_a : a ∈ r := mem_of_head h.hd
theorem RungData.mem_b : b ∈ r := mem_of_last h.tl
theorem RungData.mem_S (hS : IsStepConnected G A C B) {x : V} (hx : x ∈ r) : x ∈ A ∪ B ∪ C := by
  by_cases hxa : x = a
  · subst hxa; exact Or.inl (Or.inl h.ha)
  by_cases hxb : x = b
  · subst hxb; exact Or.inl (Or.inr h.hb)
  exact Or.inr (h.mid x hx hxa hxb)
theorem RungData.ne (hS : IsStepConnected G A C B) : a ≠ b := by
  rintro rfl; exact Set.disjoint_left.mp (sc_dAB hS) h.ha h.hb
theorem RungData.len (hS : IsStepConnected G A C B) : 2 ≤ r.length :=
  len_two_of_ne h.hd h.tl (h.ne hS)
theorem RungData.memA_iff (hS : IsStepConnected G A C B) {x : V} (hx : x ∈ r) : x ∈ A ↔ x = a := by
  constructor
  · intro hxA
    by_contra hxa
    by_cases hxb : x = b
    · subst hxb; exact Set.disjoint_left.mp (sc_dAB hS) hxA h.hb
    · exact Set.disjoint_left.mp (sc_dAC hS) hxA (h.mid x hx hxa hxb)
  · rintro rfl; exact h.ha
theorem RungData.memB_iff (hS : IsStepConnected G A C B) {x : V} (hx : x ∈ r) : x ∈ B ↔ x = b := by
  constructor
  · intro hxB
    by_contra hxb
    by_cases hxa : x = a
    · subst hxa; exact Set.disjoint_left.mp (sc_dAB hS) h.ha hxB
    · exact Set.disjoint_left.mp (sc_dBC hS) hxB (h.mid x hx hxa hxb)
  · rintro rfl; exact h.hb
theorem RungData.memBC (hS : IsStepConnected G A C B) {x : V} (hx : x ∈ r) (hxa : x ≠ a) :
    x ∈ B ∪ C := by
  by_cases hxb : x = b
  · subst hxb; exact Or.inl h.hb
  · exact Or.inr (h.mid x hx hxa hxb)
theorem RungData.memAC (hS : IsStepConnected G A C B) {x : V} (hx : x ∈ r) (hxb : x ≠ b) :
    x ∈ A ∪ C := by
  by_cases hxa : x = a
  · subst hxa; exact Or.inl h.ha
  · exact Or.inr (h.mid x hx hxa hxb)
end rd
structure StepData (G : SimpleGraph V) (A C B : Set V) (r₁ r₂ : List V) (a₁ b₁ a₂ b₂ : V) :
    Prop where
  r1 : RungData G A C B r₁ a₁ b₁
  r2 : RungData G A C B r₂ a₂ b₂
  disj : ∀ x ∈ r₁, x ∉ r₂
  adj : ∀ x ∈ r₁, ∀ y ∈ r₂, G.Adj x y ↔ (x = a₁ ∧ y = a₂) ∨ (x = b₁ ∧ y = b₂)
theorem step_data {r₁ r₂ : List V} (h : IsStep G A C B r₁ r₂) :
    ∃ a₁ b₁ a₂ b₂, StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂ := by
  obtain ⟨h1, h2, hd, ha⟩ := h
  obtain ⟨a₁, b₁, d1⟩ := rung_data h1
  obtain ⟨a₂, b₂, d2⟩ := rung_data h2
  refine ⟨a₁, b₁, a₂, b₂, d1, d2, hd, ?_⟩
  intro x hx y hy
  rw [ha x hx y hy, d1.hd, d2.hd, d1.tl, d2.tl]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
theorem StepData.isStep {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (h : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂) : IsStep G A C B r₁ r₂ := by
  refine ⟨h.r1.isRung, h.r2.isRung, h.disj, ?_⟩
  intro x hx y hy
  rw [h.adj x hx y hy, h.r1.hd, h.r2.hd, h.r1.tl, h.r2.tl]
  simp only [Option.some.injEq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
theorem StepData.symm {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (h : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂) : StepData G A C B r₂ r₁ a₂ b₂ a₁ b₁ := by
  refine ⟨h.r2, h.r1, fun x hx hx' => h.disj x hx' hx, ?_⟩
  intro x hx y hy
  rw [G.adj_comm, h.adj y hy x hx]
  tauto
theorem StepData.adj_a {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (h : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂) : G.Adj a₁ a₂ :=
  (h.adj a₁ h.r1.mem_a a₂ h.r2.mem_a).mpr (Or.inl ⟨rfl, rfl⟩)
theorem StepData.adj_b {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (h : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂) : G.Adj b₁ b₂ :=
  (h.adj b₁ h.r1.mem_b b₂ h.r2.mem_b).mpr (Or.inr ⟨rfl, rfl⟩)
theorem sc_stepdata_of_mem (hS : IsStepConnected G A C B) {v : V} (hv : v ∈ A ∪ B ∪ C) :
    ∃ r₁ r₂ a₁ b₁ a₂ b₂, StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂ ∧ v ∈ r₁ := by
  obtain ⟨r₁, r₂, hs, hv⟩ := sc_step_of_mem hS hv
  obtain ⟨a₁, b₁, a₂, b₂, hd⟩ := step_data hs
  exact ⟨r₁, r₂, a₁, b₁, a₂, b₂, hd, hv⟩
theorem sc_some_step (hS : IsStepConnected G A C B) :
    ∃ r₁ r₂ a₁ b₁ a₂ b₂, StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂ := by
  obtain ⟨a, ha⟩ := sc_Ane hS
  obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hd, -⟩ := sc_stepdata_of_mem hS (Or.inl (Or.inl ha))
  exact ⟨r₁, r₂, a₁, b₁, a₂, b₂, hd⟩
theorem sc_split_A (hS : IsStepConnected G A C B) (P : V → Prop) {x y : V} (hx : x ∈ A)
    (hy : y ∈ A) (hPx : P x) (hPy : ¬ P y) :
    ∃ r₁ r₂ a₁ b₁ a₂ b₂, StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂ ∧ P a₁ ∧ ¬ P a₂ := by
  obtain ⟨r₁, r₂, hs, ⟨x', hx', h1⟩, ⟨y', hy', h2⟩⟩ :=
    hS.2.2.1 {z | z ∈ A ∧ P z} {z | z ∈ A ∧ ¬ P z} ⟨x, hx, hPx⟩ ⟨y, hy, hPy⟩
      (Set.disjoint_left.mpr fun z hz hz' => hz'.2 hz.2)
      (by ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto)
  obtain ⟨a₁, b₁, a₂, b₂, hd⟩ := step_data hs
  rw [hd.r1.hd] at h1; rw [hd.r2.hd] at h2
  have e1 := Option.some_inj.mp h1; have e2 := Option.some_inj.mp h2
  exact ⟨r₁, r₂, a₁, b₁, a₂, b₂, hd, by rw [e1]; exact hx'.2, by rw [e2]; exact hy'.2⟩
theorem sc_split_B (hS : IsStepConnected G A C B) (P : V → Prop) {x y : V} (hx : x ∈ B)
    (hy : y ∈ B) (hPx : P x) (hPy : ¬ P y) :
    ∃ r₁ r₂ a₁ b₁ a₂ b₂, StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂ ∧ P b₁ ∧ ¬ P b₂ := by
  obtain ⟨r₁, r₂, hs, ⟨x', hx', h1⟩, ⟨y', hy', h2⟩⟩ :=
    hS.2.2.2 {z | z ∈ B ∧ P z} {z | z ∈ B ∧ ¬ P z} ⟨x, hx, hPx⟩ ⟨y, hy, hPy⟩
      (Set.disjoint_left.mpr fun z hz hz' => hz'.2 hz.2)
      (by ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto)
  obtain ⟨a₁, b₁, a₂, b₂, hd⟩ := step_data hs
  rw [hd.r1.tl] at h1; rw [hd.r2.tl] at h2
  have e1 := Option.some_inj.mp h1; have e2 := Option.some_inj.mp h2
  exact ⟨r₁, r₂, a₁, b₁, a₂, b₂, hd, by rw [e1]; exact hx'.2, by rw [e2]; exact hy'.2⟩
end strip
structure BanData (G : SimpleGraph V) (A C B : Set V) (r : List V) (a₀ b₀ : V) : Prop where
  ip : IsInducedPath G r
  out : ∀ x ∈ r, x ∉ A ∪ B ∪ C
  hd : r.head? = some a₀
  tl : r.getLast? = some b₀
  ls : IsLeftStar G A C B a₀
  rs : IsRightStar G A C B b₀
  int : ∀ x ∈ r, x ≠ a₀ → x ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s
theorem ban_data {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
    (h : IsBanister G A C B r) (ha : r.head? = some a₀) (hb : r.getLast? = some b₀) :
    BanData G A C B r a₀ b₀ := by
  obtain ⟨hip, hout, a, b, h1, h2, h3, h4, h5⟩ := h
  rw [ha] at h1; rw [hb] at h2
  cases h1; cases h2
  exact ⟨hip, hout, ha, hb, h3, h4, h5⟩
theorem BanData.isBanister {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
    (h : BanData G A C B r a₀ b₀) : IsBanister G A C B r :=
  ⟨h.ip, h.out, a₀, b₀, h.hd, h.tl, h.ls, h.rs, h.int⟩
section ban
variable {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
theorem BanData.mem_a (h : BanData G A C B r a₀ b₀) : a₀ ∈ r := mem_of_head h.hd
theorem BanData.mem_b (h : BanData G A C B r a₀ b₀) : b₀ ∈ r := mem_of_last h.tl
theorem BanData.ne (h : BanData G A C B r a₀ b₀) (hS : IsStepConnected G A C B) : a₀ ≠ b₀ := by
  rintro rfl
  obtain ⟨a, ha⟩ := sc_Ane hS
  have h1 := h.ls.2.1 a ha
  obtain ⟨b, hb⟩ := sc_Bne hS
  exact h.ls.2.2 b (Or.inl hb) (h.rs.2.1 b hb)
theorem BanData.a_adj (h : BanData G A C B r a₀ b₀) {s : V} (hs : s ∈ A ∪ B ∪ C) :
    G.Adj a₀ s ↔ s ∈ A := by
  constructor
  · intro ha
    rcases hs with (hs | hs) | hs
    · exact hs
    · exact absurd ha (h.ls.2.2 s (Or.inl hs))
    · exact absurd ha (h.ls.2.2 s (Or.inr hs))
  · intro hs; exact h.ls.2.1 s hs
theorem BanData.b_adj (h : BanData G A C B r a₀ b₀) {s : V} (hs : s ∈ A ∪ B ∪ C) :
    G.Adj b₀ s ↔ s ∈ B := by
  constructor
  · intro ha
    rcases hs with (hs | hs) | hs
    · exact absurd ha (h.rs.2.2 s (Or.inl hs))
    · exact hs
    · exact absurd ha (h.rs.2.2 s (Or.inr hs))
  · intro hs; exact h.rs.2.1 s hs
theorem BanData.rev (h : BanData G A C B r a₀ b₀) : BanData G B C A r.reverse b₀ a₀ := by
  refine ⟨ip_reverse h.ip, ?_, by rw [List.head?_reverse]; exact h.tl,
    by rw [List.getLast?_reverse]; exact h.hd, ?_, ?_, ?_⟩
  · intro x hx
    have := h.out x (List.mem_reverse.mp hx)
    simp only [Set.mem_union] at this ⊢; tauto
  · refine ⟨?_, h.rs.2.1, ?_⟩
    · have := h.rs.1; simp only [Set.mem_union] at this ⊢; tauto
    · intro x hx; exact h.rs.2.2 x (by simp only [Set.mem_union] at hx ⊢; tauto)
  · refine ⟨?_, h.ls.2.1, ?_⟩
    · have := h.ls.1; simp only [Set.mem_union] at this ⊢; tauto
    · intro x hx; exact h.ls.2.2 x (by simp only [Set.mem_union] at hx ⊢; tauto)
  · intro x hx h1 h2 s hs
    exact h.int x (List.mem_reverse.mp hx) h2 h1 s (by simp only [Set.mem_union] at hs ⊢; tauto)
end ban
theorem rung_rev {G : SimpleGraph V} {A C B : Set V} {r : List V} {a b : V}
    (h : RungData G A C B r a b) : RungData G B C A r.reverse b a :=
  ⟨ip_reverse h.ip, by rw [List.head?_reverse]; exact h.tl, by rw [List.getLast?_reverse]; exact h.hd,
    h.hb, h.ha, fun x hx h1 h2 => h.mid x (List.mem_reverse.mp hx) h2 h1⟩
theorem isRung_rev {G : SimpleGraph V} {A C B : Set V} {r : List V} (h : IsRung G A C B r) :
    IsRung G B C A r.reverse := by
  obtain ⟨a, b, hd⟩ := rung_data h
  exact (rung_rev hd).isRung
theorem isStep_rev {G : SimpleGraph V} {A C B : Set V} {r₁ r₂ : List V}
    (h : IsStep G A C B r₁ r₂) : IsStep G B C A r₁.reverse r₂.reverse := by
  obtain ⟨h1, h2, hd, ha⟩ := h
  refine ⟨isRung_rev h1, isRung_rev h2, fun x hx hx' => hd x (List.mem_reverse.mp hx)
    (List.mem_reverse.mp hx'), ?_⟩
  intro x hx y hy
  rw [ha x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)]
  simp only [List.head?_reverse, List.getLast?_reverse]
  tauto
theorem dsRung_rev {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B r) :
    StrongPerfectGraph.DoubleSplit.IsRung G B C A r.reverse := by
  obtain ⟨hip, a, b, h1, h2, h3, h4, h5⟩ := h
  refine ⟨ip_reverse hip, b, a, by rw [List.head?_reverse]; exact h2,
    by rw [List.getLast?_reverse]; exact h1, ?_, ?_, ?_⟩
  · intro v hv; exact h4 v (List.mem_reverse.mp hv)
  · intro v hv; exact h3 v (List.mem_reverse.mp hv)
  · intro v hv hv1 hv2; exact h5 v (List.mem_reverse.mp hv) hv2 hv1
theorem sc_rev {G : SimpleGraph V} {A C B : Set V} (hS : IsStepConnected G A C B) :
    IsStepConnected G B C A := by
  obtain ⟨⟨dAB, dAC, dBC, hA, hB, hr⟩, hst, hpA, hpB⟩ := hS
  refine ⟨⟨dAB.symm, dBC, dAC, hB, hA, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨p, hp, hvp⟩ := hr v (by simp only [Set.mem_union] at hv ⊢; tauto)
    exact ⟨p.reverse, dsRung_rev hp, List.mem_reverse.mpr hvp⟩
  · intro v hv
    obtain ⟨r₁, r₂, hs, h⟩ := hst v (by simp only [Set.mem_union] at hv ⊢; tauto)
    exact ⟨r₁.reverse, r₂.reverse, isStep_rev hs, by simpa using h⟩
  · intro X Y hX hY hXY hU
    obtain ⟨r₁, r₂, hs, h1, h2⟩ := hpB X Y hX hY hXY hU
    refine ⟨r₁.reverse, r₂.reverse, isStep_rev hs, ?_, ?_⟩
    · simpa [List.head?_reverse] using h1
    · simpa [List.head?_reverse] using h2
  · intro X Y hX hY hXY hU
    obtain ⟨r₁, r₂, hs, h1, h2⟩ := hpA X Y hX hY hXY hU
    refine ⟨r₁.reverse, r₂.reverse, isStep_rev hs, ?_, ?_⟩
    · simpa [List.getLast?_reverse] using h1
    · simpa [List.getLast?_reverse] using h2
theorem union_rev (A C B : Set V) : B ∪ A ∪ C = A ∪ B ∪ C := by
  ext x; simp only [Set.mem_union]; tauto
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem ipM {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) :
    StrongPerfectGraph.Main.IsInducedPath G l := h
theorem ipO {G : SimpleGraph V} {l : List V} (h : StrongPerfectGraph.Main.IsInducedPath G l) :
    IsInducedPath G l := h
theorem mkPrism {G : SimpleGraph V} (p0 p1 p2 : List V) (a0 b0 a1 b1 a2 b2 : V)
    (i0 : IsInducedPath G p0) (i1 : IsInducedPath G p1) (i2 : IsInducedPath G p2)
    (l0 : 2 ≤ p0.length) (l1 : 2 ≤ p1.length) (l2 : 2 ≤ p2.length)
    (h0 : p0.head? = some a0) (h1 : p1.head? = some a1) (h2 : p2.head? = some a2)
    (t0 : p0.getLast? = some b0) (t1 : p1.getLast? = some b1) (t2 : p2.getLast? = some b2)
    (d01 : ∀ x ∈ p0, x ∉ p1) (d02 : ∀ x ∈ p0, x ∉ p2) (d12 : ∀ x ∈ p1, x ∉ p2)
    (c01 : ∀ x ∈ p0, ∀ y ∈ p1, G.Adj x y ↔ (x = a0 ∧ y = a1) ∨ (x = b0 ∧ y = b1))
    (c02 : ∀ x ∈ p0, ∀ y ∈ p2, G.Adj x y ↔ (x = a0 ∧ y = a2) ∨ (x = b0 ∧ y = b2))
    (c12 : ∀ x ∈ p1, ∀ y ∈ p2, G.Adj x y ↔ (x = a1 ∧ y = a2) ∨ (x = b1 ∧ y = b2)) :
    SPGT.IsPrism G ![p0, p1, p2] := by
  have hh : ∀ i, (![p0, p1, p2] i).head? = some (![a0, a1, a2] i) := by
    intro i; fin_cases i <;> assumption
  have ht : ∀ i, (![p0, p1, p2] i).getLast? = some (![b0, b1, b2] i) := by
    intro i; fin_cases i <;> assumption
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨ipM i0, l0⟩
    · exact ⟨ipM i1, l1⟩
    · exact ⟨ipM i2, l2⟩
  · intro i j hij x hx hx'
    fin_cases i <;> fin_cases j <;> simp at hij hx hx'
    · exact d01 x hx hx'
    · exact d02 x hx hx'
    · exact d01 x hx' hx
    · exact d12 x hx hx'
    · exact d02 x hx' hx
    · exact d12 x hx' hx
  · intro i j hij x hx y hy
    rw [hh i, hh j, ht i, ht j]
    simp only [Option.some.injEq]
    fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢
    · rw [c01 x hx y hy]; tauto
    · rw [c02 x hx y hy]; tauto
    · rw [G.adj_comm, c01 y hy x hx]; tauto
    · rw [c12 x hx y hy]; tauto
    · rw [G.adj_comm, c02 y hy x hx]; tauto
    · rw [G.adj_comm, c12 y hy x hx]; tauto
theorem mkPrism_hd (p0 p1 p2 : List V) (a0 a1 a2 : V)
    (h0 : p0.head? = some a0) (h1 : p1.head? = some a1) (h2 : p2.head? = some a2) :
    ∀ i, (![p0, p1, p2] i).head? = some (![a0, a1, a2] i) := by
  intro i; fin_cases i <;> assumption
theorem mkPrism_tl (p0 p1 p2 : List V) (b0 b1 b2 : V)
    (t0 : p0.getLast? = some b0) (t1 : p1.getLast? = some b1) (t2 : p2.getLast? = some b2) :
    ∀ i, (![p0, p1, p2] i).getLast? = some (![b0, b1, b2] i) := by
  intro i; fin_cases i <;> assumption
section
variable {G : SimpleGraph V} {A C B : Set V}
theorem ban_rung_adj (hS : IsStepConnected G A C B) {r p : List V} {a₀ b₀ a b : V}
    (hr : BanData G A C B r a₀ b₀) (hp : RungData G A C B p a b) :
    ∀ x ∈ r, ∀ y ∈ p, G.Adj x y ↔ (x = a₀ ∧ y = a) ∨ (x = b₀ ∧ y = b) := by
  intro x hx y hy
  have hyS := hp.mem_S hS hy
  have hne := hr.ne hS
  by_cases hxa : x = a₀
  · subst hxa
    rw [hr.a_adj hyS, hp.memA_iff hS hy]
    constructor
    · intro h; exact Or.inl ⟨rfl, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h hne
  by_cases hxb : x = b₀
  · subst hxb
    rw [hr.b_adj hyS, hp.memB_iff hS hy]
    constructor
    · intro h; exact Or.inr ⟨rfl, h⟩
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h.symm hne
      · exact h
  · constructor
    · intro h; exact absurd h (hr.int x hx hxa hxb y hyS)
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact absurd h hxa
      · exact absurd h hxb
theorem ban_rung_disj (hS : IsStepConnected G A C B) {r p : List V} {a₀ b₀ a b : V}
    (hr : BanData G A C B r a₀ b₀) (hp : RungData G A C B p a b) : ∀ x ∈ r, x ∉ p :=
  fun x hx hx' => hr.out x hx (hp.mem_S hS hx')
theorem prism_of_step (hS : IsStepConnected G A C B) {r r₁ r₂ : List V} {a₀ b₀ a₁ b₁ a₂ b₂ : V}
    (hr : BanData G A C B r a₀ b₀) (hst : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂) :
    SPGT.IsPrism G ![r, r₁, r₂] :=
  mkPrism r r₁ r₂ a₀ b₀ a₁ b₁ a₂ b₂ hr.ip hst.r1.ip hst.r2.ip
    (len_two_of_ne hr.hd hr.tl (hr.ne hS)) (hst.r1.len hS) (hst.r2.len hS)
    hr.hd hst.r1.hd hst.r2.hd hr.tl hst.r1.tl hst.r2.tl
    (ban_rung_disj hS hr hst.r1) (ban_rung_disj hS hr hst.r2) hst.disj
    (ban_rung_adj hS hr hst.r1) (ban_rung_adj hS hr hst.r2) hst.adj
end
theorem vi_even_prism {G : SimpleGraph V} {P : Fin 3 → List V} (h : SPGT.IsEvenPrism G P) :
    StrongPerfectGraph.OddPrism.ContainsEvenPrism G := by
  obtain ⟨⟨hp, hd, ha⟩, hev⟩ := h
  have hP : ![P 0, P 1, P 2] = P := by
    funext i; fin_cases i <;> rfl
  refine ⟨P 0, P 1, P 2, ⟨?_, ?_, ?_⟩, hev 0, hev 1, hev 2⟩
  · intro i
    simp only [hP]
    exact ⟨ipO (hp i).1, by have := (hp i).2; omega⟩
  · simp only [hP]; exact hd
  · simp only [hP]; exact ha
theorem not_all_even {G : SimpleGraph V} {P : Fin 3 → List V} (hP : SPGT.IsPrism G P)
    (hno : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) : ¬ ∀ i, Even ((P i).length - 1) :=
  fun h => hno (vi_even_prism ⟨hP, h⟩)
theorem infix_of_get {α : Type*} {l : List α} {t : ℕ} {x y : α} (hx : l[t]? = some x)
    (hy : l[t + 1]? = some y) : [x, y] <:+: l := by
  have ht : t + 1 < l.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hy; simp at hy
  have hd : l.drop t = x :: y :: l.drop (t + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at hx hy
    rw [Option.some_inj.mp hx, Option.some_inj.mp hy]
  have h1 : [x, y] <+: l.drop t := by rw [hd]; exact ⟨l.drop (t + 2), rfl⟩
  exact h1.isInfix.trans (List.drop_suffix t l).isInfix
theorem appearsIn_of_nondeg {G : SimpleGraph V} (h : SPGT.AppearsK4Nondegenerate G) :
    AppearsIn K4 G := by
  obtain ⟨n, H, br, R, hK, hbip, -, hemb⟩ := h
  obtain ⟨hinj, hpath, hcov, hbr, hint, hadj⟩ := hK
  refine ⟨n, H, ?_, hbip, hemb⟩
  let t : Fin 4 → Fin 4 → List (Fin n) := fun u v => if u < v then R u v else (R v u).reverse
  have hlt : ∀ u v, u < v → t u v = R u v := fun u v h => if_pos h
  have hgt : ∀ u v, v < u → t u v = (R v u).reverse := fun u v h => if_neg (not_lt.mpr h.le)
  have hchain : ∀ i j, i < j → (R i j).IsChain H.Adj := by
    intro i j hij
    rw [List.isChain_iff_getElem]
    intro s hs
    rw [hadj]
    exact ⟨i, j, hij, s, hs, Or.inl ⟨by simp [List.getElem?_eq_getElem (show s < (R i j).length by omega)],
      by simp [List.getElem?_eq_getElem hs]⟩⟩
  have hnf : ∀ u v, u ≠ v → ∃ i j, i < j ∧ s(u, v) = s(i, j) ∧ (∀ z, z ∈ t u v ↔ z ∈ R i j) ∧
      ((br u = br i ∧ br v = br j) ∨ (br u = br j ∧ br v = br i)) := by
    intro u v huv
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, rfl, fun z => by rw [hlt u v h], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, u, h, Sym2.eq_swap, fun z => by rw [hgt u v h, List.mem_reverse],
        Or.inr ⟨rfl, rfl⟩⟩
  refine ⟨⟨br, hinj⟩, t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    have huv' : u ≠ v := huv
    rcases lt_or_gt_of_ne huv' with h | h
    · rw [hlt u v h, hgt v u h]
    · rw [hlt v u h, hgt u v h, List.reverse_reverse]
  · intro u v huv
    have huv' : u ≠ v := huv
    simp only [Function.Embedding.coeFn_mk]
    rcases lt_or_gt_of_ne huv' with h | h
    · rw [hlt u v h]
      exact ⟨(hpath u v h).2.2.1, (hpath u v h).2.2.2, (hpath u v h).2.1, hchain u v h⟩
    · rw [hgt u v h]
      refine ⟨by rw [List.head?_reverse]; exact (hpath v u h).2.2.2,
        by rw [List.getLast?_reverse]; exact (hpath v u h).2.2.1,
        List.nodup_reverse.mpr (hpath v u h).2.1, ?_⟩
      rw [List.isChain_reverse]; exact (hchain v u h).imp (fun a b hab => hab.symm)
  · intro u v huv z hz hzu hzv
    have huv' : u ≠ v := huv
    obtain ⟨i, j, hij, -, hm, he⟩ := hnf u v huv'
    rintro ⟨k, rfl⟩
    simp only [Function.Embedding.coeFn_mk] at hzu hzv ⊢
    rcases hbr i j hij k ((hm _).mp hz) with rfl | rfl
    · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hzu h1.symm
      · exact hzv h2.symm
    · rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hzv h2.symm
      · exact hzu h1.symm
  · intro u v u' v' huv huv' hne z hz hz'
    obtain ⟨i, j, hij, hs1, hm1, -⟩ := hnf u v huv
    obtain ⟨k, l, hkl, hs2, hm2, -⟩ := hnf u' v' huv'
    have hne' : (i, j) ≠ (k, l) := by
      intro e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact hne (hs1.trans hs2.symm)
    obtain ⟨m, hm⟩ := hint i j k l hij hkl hne' z ((hm1 z).mp hz) ((hm2 z).mp hz')
    exact ⟨m, hm.symm⟩
  · intro z
    obtain ⟨i, j, hij, hz⟩ := hcov z
    right
    exact ⟨i, j, ne_of_lt hij, by rw [hlt i j hij]; exact hz⟩
  · intro a b hab
    obtain ⟨i, j, hij, s, hs, hor⟩ := (hadj a b).mp hab
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨i, j, ne_of_lt hij, by rw [hlt i j hij]; exact infix_of_get h1 h2⟩
    · refine ⟨j, i, ne_of_gt hij, ?_⟩
      rw [hgt j i hij]
      have := infix_of_get h1 h2
      have h' : [b, a].reverse <:+: (R i j).reverse := List.reverse_infix.mpr this
      simpa using h'
theorem not_nondeg {G : SimpleGraph V} (h : ¬ AppearsIn K4 G) : ¬ SPGT.AppearsK4Nondegenerate G :=
  fun h' => h (appearsIn_of_nondeg h')
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
section
variable {G : SimpleGraph V} {A C B : Set V}
theorem isRung_mono {A' C' B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') {r : List V}
    (h : IsRung G A C B r) : IsRung G A' C' B' r := by
  obtain ⟨hip, a, b, h1, h2, h3, h4, h5⟩ := h
  exact ⟨hip, a, b, h1, h2, hA h3, hB h4, fun x hx hxa hxb => hC (h5 x hx hxa hxb)⟩
theorem isStep_mono {A' C' B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') {r₁ r₂ : List V}
    (h : IsStep G A C B r₁ r₂) : IsStep G A' C' B' r₁ r₂ :=
  ⟨isRung_mono hA hB hC h.1, isRung_mono hA hB hC h.2.1, h.2.2.1, h.2.2.2⟩
theorem ds_of_rung (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C) {r : List V}
    (h : IsRung G A C B r) : StrongPerfectGraph.DoubleSplit.IsRung G A C B r := by
  obtain ⟨hip, a, b, h1, h2, h3, h4, h5⟩ := h
  have hab : a ≠ b := by rintro rfl; exact Set.disjoint_left.mp dAB h3 h4
  refine ⟨hip, a, b, h1, h2, ?_, ?_, h5⟩
  · intro v hv
    constructor
    · intro hvA
      by_contra hva
      by_cases hvb : v = b
      · subst hvb; exact Set.disjoint_left.mp dAB hvA h4
      · exact Set.disjoint_left.mp dAC hvA (h5 v hv hva hvb)
    · rintro rfl; exact h3
  · intro v hv
    constructor
    · intro hvB
      by_contra hvb
      by_cases hva : v = a
      · subst hva; exact Set.disjoint_left.mp dAB h3 hvB
      · exact Set.disjoint_left.mp dBC hvB (h5 v hv hva hvb)
    · rintro rfl; exact h4
theorem ds_rung_sub (dAB : Disjoint A B) {r : List V}
    (h : StrongPerfectGraph.DoubleSplit.IsRung G A C B r) : ∀ x ∈ r, x ∈ A ∪ B ∪ C := by
  obtain ⟨hip, a, b, h1, h2, h3, h4, h5⟩ := h
  intro x hx
  by_cases hxa : x = a
  · exact Or.inl (Or.inl ((h3 x hx).mpr hxa))
  by_cases hxb : x = b
  · exact Or.inl (Or.inr ((h4 x hx).mpr hxb))
  exact Or.inr (h5 x hx hxa hxb)
theorem sc_extend (hS : IsStepConnected G A C B) (A' C' B' : Set V)
    (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C')
    (dAB' : Disjoint A' B') (dAC' : Disjoint A' C') (dBC' : Disjoint B' C')
    (hA' : ∀ x ∈ A', x ∈ A ∪ B ∪ C → x ∈ A) (hB' : ∀ x ∈ B', x ∈ A ∪ B ∪ C → x ∈ B)
    (hC' : ∀ x ∈ C', x ∈ A ∪ B ∪ C → x ∈ C)
    (hstepNew : ∀ v ∈ A' ∪ B' ∪ C', v ∉ A ∪ B ∪ C →
      ∃ r₁ r₂, IsStep G A' C' B' r₁ r₂ ∧ (v ∈ r₁ ∨ v ∈ r₂))
    (hAnew : ∀ x ∈ A', x ∉ A → ∃ r₁ r₂, IsStep G A' C' B' r₁ r₂ ∧ r₁.head? = some x ∧
      ∃ y ∈ A, r₂.head? = some y)
    (hBnew : ∀ x ∈ B', x ∉ B → ∃ r₁ r₂, IsStep G A' C' B' r₁ r₂ ∧ r₁.getLast? = some x ∧
      ∃ y ∈ B, r₂.getLast? = some y) :
    IsStepConnected G A' C' B' := by
  obtain ⟨⟨dAB, dAC, dBC, hAne, hBne, hrung⟩, hst, hpA, hpB⟩ := hS
  refine ⟨⟨dAB', dAC', dBC', hAne.mono hA, hBne.mono hB, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv
    by_cases hvS : v ∈ A ∪ B ∪ C
    · obtain ⟨p, hp, hvp⟩ := hrung v hvS
      refine ⟨p, ?_, hvp⟩
      have hsub := ds_rung_sub dAB hp
      obtain ⟨hip, a, b, h1, h2, h3, h4, h5⟩ := hp
      refine ⟨hip, a, b, h1, h2, ?_, ?_, ?_⟩
      · intro x hx
        rw [← h3 x hx]
        exact ⟨fun h => hA' x h (hsub x hx), fun h => hA h⟩
      · intro x hx
        rw [← h4 x hx]
        exact ⟨fun h => hB' x h (hsub x hx), fun h => hB h⟩
      · intro x hx hxa hxb; exact hC (h5 x hx hxa hxb)
    · obtain ⟨r₁, r₂, hs, h⟩ := hstepNew v hv hvS
      rcases h with h | h
      · exact ⟨r₁, ds_of_rung dAB' dAC' dBC' hs.1, h⟩
      · exact ⟨r₂, ds_of_rung dAB' dAC' dBC' hs.2.1, h⟩
  · intro v hv
    by_cases hvS : v ∈ A ∪ B ∪ C
    · obtain ⟨r₁, r₂, hs, h⟩ := hst v hvS
      exact ⟨r₁, r₂, isStep_mono hA hB hC hs, h⟩
    · exact hstepNew v hv hvS
  · intro X Y hX hY hXY hU
    have hXA : ∀ x ∈ X, x ∈ A' := fun x hx => hU ▸ Or.inl hx
    have hYA : ∀ x ∈ Y, x ∈ A' := fun x hx => hU ▸ Or.inr hx
    by_cases h1 : (X ∩ A).Nonempty
    · by_cases h2 : (Y ∩ A).Nonempty
      · obtain ⟨r₁, r₂, hs, ⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hpA (X ∩ A) (Y ∩ A) h1 h2
          (Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left hXY)
          (by
            ext z; constructor
            · rintro (⟨-, hz⟩ | ⟨-, hz⟩) <;> exact hz
            · intro hz
              have : z ∈ X ∪ Y := hU ▸ hA hz
              rcases this with h | h
              · exact Or.inl ⟨h, hz⟩
              · exact Or.inr ⟨h, hz⟩)
        exact ⟨r₁, r₂, isStep_mono hA hB hC hs, ⟨x, hx.1, hx1⟩, ⟨y, hy.1, hy1⟩⟩
      · obtain ⟨y, hy⟩ := hY
        have hyA : y ∉ A := fun h => h2 ⟨y, hy, h⟩
        obtain ⟨r₁, r₂, hs, hy1, z, hz, hz1⟩ := hAnew y (hYA y hy) hyA
        have hzX : z ∈ X := by
          have : z ∈ X ∪ Y := hU ▸ hA hz
          rcases this with h | h
          · exact h
          · exact absurd ⟨z, h, hz⟩ h2
        exact ⟨r₂, r₁, step_symm hs, ⟨z, hzX, hz1⟩, ⟨y, hy, hy1⟩⟩
    · obtain ⟨x, hx⟩ := hX
      have hxA : x ∉ A := fun h => h1 ⟨x, hx, h⟩
      obtain ⟨r₁, r₂, hs, hx1, z, hz, hz1⟩ := hAnew x (hXA x hx) hxA
      have hzY : z ∈ Y := by
        have : z ∈ X ∪ Y := hU ▸ hA hz
        rcases this with h | h
        · exact absurd ⟨z, h, hz⟩ h1
        · exact h
      exact ⟨r₁, r₂, hs, ⟨x, hx, hx1⟩, ⟨z, hzY, hz1⟩⟩
  · intro X Y hX hY hXY hU
    have hXB : ∀ x ∈ X, x ∈ B' := fun x hx => hU ▸ Or.inl hx
    have hYB : ∀ x ∈ Y, x ∈ B' := fun x hx => hU ▸ Or.inr hx
    by_cases h1 : (X ∩ B).Nonempty
    · by_cases h2 : (Y ∩ B).Nonempty
      · obtain ⟨r₁, r₂, hs, ⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hpB (X ∩ B) (Y ∩ B) h1 h2
          (Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left hXY)
          (by
            ext z; constructor
            · rintro (⟨-, hz⟩ | ⟨-, hz⟩) <;> exact hz
            · intro hz
              have : z ∈ X ∪ Y := hU ▸ hB hz
              rcases this with h | h
              · exact Or.inl ⟨h, hz⟩
              · exact Or.inr ⟨h, hz⟩)
        exact ⟨r₁, r₂, isStep_mono hA hB hC hs, ⟨x, hx.1, hx1⟩, ⟨y, hy.1, hy1⟩⟩
      · obtain ⟨y, hy⟩ := hY
        have hyB : y ∉ B := fun h => h2 ⟨y, hy, h⟩
        obtain ⟨r₁, r₂, hs, hy1, z, hz, hz1⟩ := hBnew y (hYB y hy) hyB
        have hzX : z ∈ X := by
          have : z ∈ X ∪ Y := hU ▸ hB hz
          rcases this with h | h
          · exact h
          · exact absurd ⟨z, h, hz⟩ h2
        exact ⟨r₂, r₁, step_symm hs, ⟨z, hzX, hz1⟩, ⟨y, hy, hy1⟩⟩
    · obtain ⟨x, hx⟩ := hX
      have hxB : x ∉ B := fun h => h1 ⟨x, hx, h⟩
      obtain ⟨r₁, r₂, hs, hx1, z, hz, hz1⟩ := hBnew x (hXB x hx) hxB
      have hzY : z ∈ Y := by
        have : z ∈ X ∪ Y := hU ▸ hB hz
        rcases this with h | h
        · exact absurd ⟨z, h, hz⟩ h1
        · exact h
      exact ⟨r₁, r₂, hs, ⟨x, hx, hx1⟩, ⟨z, hzY, hz1⟩⟩
theorem sc_extend1 (hS : IsStepConnected G A C B) {P T : List V} (NA NB NC : Set V)
    (hN : ∀ x ∈ NA ∪ NB ∪ NC, x ∉ A ∪ B ∪ C)
    (dAB : Disjoint NA NB) (dAC : Disjoint NA NC) (dBC : Disjoint NB NC)
    (hNA : ∀ x ∈ NA, P.head? = some x) (hNB : ∀ x ∈ NB, P.getLast? = some x)
    (hNP : ∀ x ∈ NA ∪ NB ∪ NC, x ∈ P)
    (hstep : IsStep G (A ∪ NA) (C ∪ NC) (B ∪ NB) P T) (hT : IsRung G A C B T) :
    IsStepConnected G (A ∪ NA) (C ∪ NC) (B ∪ NB) := by
  obtain ⟨a, b, hTd⟩ := rung_data hT
  have dAB0 := sc_dAB hS; have dAC0 := sc_dAC hS; have dBC0 := sc_dBC hS
  have nS : ∀ x, x ∈ NA ∨ x ∈ NB ∨ x ∈ NC → x ∉ A ∪ B ∪ C := by
    intro x hx; apply hN; simp only [Set.mem_union]; tauto
  refine sc_extend hS _ _ _ Set.subset_union_left Set.subset_union_left Set.subset_union_left
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro x (hx | hx) (hx' | hx')
    · exact Set.disjoint_left.mp dAB0 hx hx'
    · exact nS x (Or.inr (Or.inl hx')) (Or.inl (Or.inl hx))
    · exact nS x (Or.inl hx) (Or.inl (Or.inr hx'))
    · exact Set.disjoint_left.mp dAB hx hx'
  · rw [Set.disjoint_left]
    rintro x (hx | hx) (hx' | hx')
    · exact Set.disjoint_left.mp dAC0 hx hx'
    · exact nS x (Or.inr (Or.inr hx')) (Or.inl (Or.inl hx))
    · exact nS x (Or.inl hx) (Or.inr hx')
    · exact Set.disjoint_left.mp dAC hx hx'
  · rw [Set.disjoint_left]
    rintro x (hx | hx) (hx' | hx')
    · exact Set.disjoint_left.mp dBC0 hx hx'
    · exact nS x (Or.inr (Or.inr hx')) (Or.inl (Or.inr hx))
    · exact nS x (Or.inr (Or.inl hx)) (Or.inr hx')
    · exact Set.disjoint_left.mp dBC hx hx'
  · rintro x (hx | hx) hxS
    · exact hx
    · exact absurd hxS (nS x (Or.inl hx))
  · rintro x (hx | hx) hxS
    · exact hx
    · exact absurd hxS (nS x (Or.inr (Or.inl hx)))
  · rintro x (hx | hx) hxS
    · exact hx
    · exact absurd hxS (nS x (Or.inr (Or.inr hx)))
  · intro v hv hvS
    have : v ∈ NA ∪ NB ∪ NC := by
      simp only [Set.mem_union] at hv hvS ⊢; tauto
    exact ⟨P, T, hstep, Or.inl (hNP v this)⟩
  · rintro x (hx | hx) hxA
    · exact absurd hx hxA
    · exact ⟨P, T, hstep, hNA x hx, a, hTd.ha, hTd.hd⟩
  · rintro x (hx | hx) hxB
    · exact absurd hx hxB
    · exact ⟨P, T, hstep, hNB x hx, b, hTd.hb, hTd.tl⟩
theorem ban_extend {r : List V} {a₀ b₀ : V} (hr : BanData G A C B r a₀ b₀) (NA NB NC : Set V)
    (hrN : ∀ x ∈ r, x ∉ NA ∪ NB ∪ NC)
    (ha : ∀ x ∈ NA, G.Adj a₀ x) (ha' : ∀ x ∈ NB ∪ NC, ¬ G.Adj a₀ x)
    (hb : ∀ x ∈ NB, G.Adj b₀ x) (hb' : ∀ x ∈ NA ∪ NC, ¬ G.Adj b₀ x)
    (hint : ∀ x ∈ r, x ≠ a₀ → x ≠ b₀ → ∀ s ∈ NA ∪ NB ∪ NC, ¬ G.Adj x s) :
    BanData G (A ∪ NA) (C ∪ NC) (B ∪ NB) r a₀ b₀ := by
  have hU : ∀ x, x ∈ (A ∪ NA) ∪ (B ∪ NB) ∪ (C ∪ NC) ↔ x ∈ A ∪ B ∪ C ∨ x ∈ NA ∪ NB ∪ NC := by
    intro x; simp only [Set.mem_union]; tauto
  refine ⟨hr.ip, ?_, hr.hd, hr.tl, ?_, ?_, ?_⟩
  · intro x hx hx'
    rcases (hU x).mp hx' with h | h
    · exact hr.out x hx h
    · exact hrN x hx h
  · refine ⟨?_, ?_, ?_⟩
    · intro h; rcases (hU a₀).mp h with h | h
      · exact hr.ls.1 h
      · exact hrN a₀ hr.mem_a h
    · rintro x (hx | hx)
      · exact hr.ls.2.1 x hx
      · exact ha x hx
    · rintro x ((hx | hx) | (hx | hx))
      · exact hr.ls.2.2 x (Or.inl hx)
      · exact ha' x (Or.inl hx)
      · exact hr.ls.2.2 x (Or.inr hx)
      · exact ha' x (Or.inr hx)
  · refine ⟨?_, ?_, ?_⟩
    · intro h; rcases (hU b₀).mp h with h | h
      · exact hr.rs.1 h
      · exact hrN b₀ hr.mem_b h
    · rintro x (hx | hx)
      · exact hr.rs.2.1 x hx
      · exact hb x hx
    · rintro x ((hx | hx) | (hx | hx))
      · exact hr.rs.2.2 x (Or.inl hx)
      · exact hb' x (Or.inl hx)
      · exact hr.rs.2.2 x (Or.inr hx)
      · exact hb' x (Or.inr hx)
  · intro x hx h1 h2 s hs
    rcases (hU s).mp hs with h | h
    · exact hr.int x hx h1 h2 s h
    · exact hint x hx h1 h2 s h
theorem max_contra {r : List V} (hK : IsMaximalStaircase G A C B r) (NA NB NC : Set V)
    (hsc : IsStepConnected G (A ∪ NA) (C ∪ NC) (B ∪ NB))
    (hban : IsBanister G (A ∪ NA) (C ∪ NC) (B ∪ NB) r)
    (hN : ∀ x ∈ NA ∪ NB ∪ NC, x ∉ A ∪ B ∪ C) (hne : (NA ∪ NB ∪ NC).Nonempty) : False := by
  apply hK.2
  refine ⟨A ∪ NA, C ∪ NC, B ∪ NB, r, ⟨hsc, hban, hK.1.2.2⟩, Set.subset_union_left,
    Set.subset_union_left, Set.subset_union_left, ?_⟩
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · simp only [Set.mem_union] at hx ⊢; tauto
  · obtain ⟨x, hx⟩ := hne
    have : x ∈ (A ∪ NA) ∪ (B ∪ NB) ∪ (C ∪ NC) := by
      simp only [Set.mem_union] at hx ⊢; tauto
    exact hN x hx (h this)
end
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem induce_adj {G : SimpleGraph V} {F : Set V} {x y : V} (hx : x ∈ F) (hy : y ∈ F)
    (h : G.Adj x y) : (G.induce F).Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  simpa [SimpleGraph.induce_adj] using h
theorem seg_reach {G : SimpleGraph V} {l : List V} (hl : IsInducedPath G l) (F : Set V) (i : ℕ) :
    ∀ j, ∀ (hj : j < l.length), i ≤ j → (∀ t, ∀ ht : t < l.length, i ≤ t → t ≤ j → l[t] ∈ F) →
      ∀ (hi : i < l.length) (h1 : l[i] ∈ F) (h2 : l[j] ∈ F),
      (G.induce F).Reachable ⟨l[i], h1⟩ ⟨l[j], h2⟩ := by
  intro j
  induction j with
  | zero =>
    intro hj hij hF hi h1 h2
    have : i = 0 := by omega
    subst this; rfl
  | succ j ih =>
    intro hj hij hF hi h1 h2
    by_cases hij' : i = j + 1
    · subst hij'; rfl
    · have hjF : l[j] ∈ F := hF j (by omega) (by omega) (by omega)
      refine (ih (by omega) (by omega) (fun t ht h3 h4 => hF t ht h3 (by omega)) hi h1 hjF).trans ?_
      apply SimpleGraph.Adj.reachable
      apply induce_adj
      exact (ip_adj_iff hl (by omega) hj).mpr (Or.inl rfl)
theorem seg_connected {G : SimpleGraph V} {l : List V} (hl : IsInducedPath G l) (F : Set V)
    (i j : ℕ) (hF : ∀ x ∈ F, ∃ t, ∃ ht : t < l.length, i ≤ t ∧ t ≤ j ∧ l[t] = x)
    (hF' : ∀ t, ∀ ht : t < l.length, i ≤ t → t ≤ j → l[t] ∈ F) :
    StrongPerfectGraph.Main.IsConnectedSet G F := by
  intro u hu w hw
  obtain ⟨s, hs, hs1, hs2, rfl⟩ := hF u hu
  obtain ⟨t, ht, ht1, ht2, rfl⟩ := hF w hw
  rcases le_total s t with hst | hst
  · exact seg_reach hl F s t ht hst (fun t' ht' h3 h4 => hF' t' ht' (by omega) (by omega)) hs hu hw
  · exact (seg_reach hl F t s hs hst (fun t' ht' h3 h4 => hF' t' ht' (by omega) (by omega))
      ht hw hu).symm
theorem singleton_connected (G : SimpleGraph V) (v : V) :
    StrongPerfectGraph.Main.IsConnectedSet G {v} := by
  intro u hu w hw
  simp only [Set.mem_singleton_iff] at hu hw
  subst hu hw; rfl
theorem interior_connected {G : SimpleGraph V} {r : List V} {a₀ b₀ : V} (hip : IsInducedPath G r)
    (ha : r.head? = some a₀) (hb : r.getLast? = some b₀) :
    StrongPerfectGraph.Main.IsConnectedSet G {x | x ∈ r ∧ x ≠ a₀ ∧ x ≠ b₀} := by
  have hpos : 0 < r.length := List.length_pos_iff.mpr hip.1
  have h0 := head_eq_getElem ha hpos
  have hl := last_eq_getElem hb hpos
  refine seg_connected hip _ 1 (r.length - 2) ?_ ?_
  · rintro x ⟨hx, hxa, hxb⟩
    obtain ⟨t, ht, rfl⟩ := exists_index hx
    refine ⟨t, ht, ?_, ?_, rfl⟩
    · by_contra h; exact hxa (by rw [← h0]; congr 1; omega)
    · by_contra h; exact hxb (by rw [← hl]; congr 1; omega)
  · intro t ht h1 h2
    refine ⟨List.getElem_mem ht, ?_, ?_⟩
    · rw [← h0]; intro h; have := idx_inj hip.2.1 ht hpos h; omega
    · rw [← hl]; intro h; have := idx_inj hip.2.1 ht (by omega) h; omega
theorem tail_path {G : SimpleGraph V} {l : List V} (hl : IsInducedPath G l) {a b v : V}
    (ha : l.head? = some a) (hb : l.getLast? = some b) (hv : v ∉ l)
    (hx : ∃ x ∈ l, x ≠ a ∧ G.Adj v x) :
    ∃ P, IsInducedPath G P ∧ P.head? = some v ∧ P.getLast? = some b ∧
      (∀ x ∈ P, x = v ∨ (x ∈ l ∧ x ≠ a)) := by
  have hpos : 0 < l.length := List.length_pos_iff.mpr hl.1
  have h0 := head_eq_getElem ha hpos
  obtain ⟨x, hxl, hxa, hvx⟩ := hx
  obtain ⟨i, hi, rfl⟩ := exists_index hxl
  obtain ⟨j, hj, hvj, hmax⟩ := exists_max_idx l (G.Adj v) ⟨i, hi, hvx⟩
  have hij : i ≤ j := by
    by_contra h; exact hmax i hi (by omega) hvx
  have hi0 : i ≠ 0 := by rintro rfl; exact hxa h0
  refine ⟨v :: l.drop j, ip_cons_drop hl hv hj hvj hmax, rfl, ?_, ?_⟩
  · rw [List.getLast?_cons, List.getLast?_drop]
    simp only [show ¬ l.length ≤ j by omega, if_false]
    rw [hb]; rfl
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl rfl
    · right
      refine ⟨List.drop_subset _ _ hy, ?_⟩
      obtain ⟨t, ht, rfl⟩ := exists_index hy
      rw [List.getElem_drop, ← h0]
      intro h
      have := idx_inj hl.2.1 (by simp at ht; omega) hpos h
      omega
theorem l24 [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (v : V)
    (Q0 Q1 Q2 : List V) (h0 h1 h2 : V)
    (p0 : IsInducedPath G Q0) (p1 : IsInducedPath G Q1) (p2 : IsInducedPath G Q2)
    (e0 : Q0.head? = some h0) (e1 : Q1.head? = some h1) (e2 : Q2.head? = some h2)
    (d01 : ∀ x ∈ Q0, x ∉ Q1) (d02 : ∀ x ∈ Q0, x ∉ Q2) (d12 : ∀ x ∈ Q1, x ∉ Q2)
    (c01 : ∀ x ∈ Q0, ∀ y ∈ Q1, (G.Adj x y ↔ x = h0 ∧ y = h1))
    (c02 : ∀ x ∈ Q0, ∀ y ∈ Q2, (G.Adj x y ↔ x = h0 ∧ y = h2))
    (c12 : ∀ x ∈ Q1, ∀ y ∈ Q2, (G.Adj x y ↔ x = h1 ∧ y = h2))
    (v0 : ∃ x ∈ Q0, G.Adj v x) (v1 : ∃ x ∈ Q1, G.Adj v x) (v2 : ∃ x ∈ Q2, G.Adj v x) :
    (G.Adj v h0 ∧ G.Adj v h1) ∨ (G.Adj v h0 ∧ G.Adj v h2) ∨ (G.Adj v h1 ∧ G.Adj v h2) := by
  have := SPGT.Tools.lemma_2_4 G hG v ![h0, h1, h2] ![Q0, Q1, Q2]
    (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption)
    (by
      intro i j hij x hx hx'
      fin_cases i <;> fin_cases j <;> simp at hij hx hx'
      · exact d01 x hx hx'
      · exact d02 x hx hx'
      · exact d01 x hx' hx
      · exact d12 x hx hx'
      · exact d02 x hx' hx
      · exact d12 x hx' hx)
    (by
      intro i j hij x hx y hy
      fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢
      · exact c01 x hx y hy
      · exact c02 x hx y hy
      · rw [G.adj_comm, c01 y hy x hx, and_comm]
      · exact c12 x hx y hy
      · rw [G.adj_comm, c02 y hy x hx, and_comm]
      · rw [G.adj_comm, c12 y hy x hx, and_comm])
    (by intro i; fin_cases i <;> assumption)
  obtain ⟨i, j, hij, hi, hj⟩ := this
  fin_cases i <;> fin_cases j <;> simp at hij hi hj ⊢ <;> tauto
theorem single_nbr_all [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G)
    (hnd : ¬ SPGT.AppearsK4Nondegenerate G)
    {R : Fin 3 → List V} {a b : Fin 3 → V} (hR : SPGT.IsPrism G R)
    (ha : ∀ i, (R i).head? = some (a i)) (hb : ∀ i, (R i).getLast? = some (b i))
    (hodd : ¬ ∀ i, Even ((R i).length - 1)) {v : V} (hvK : ∀ i, v ∉ R i)
    {i j : Fin 3} (hij : i ≠ j) {x y : V} (hx : x ∈ R i) (hy : y ∈ R j)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxa : x ∉ Set.range a ∨ y ∉ Set.range a)
    (hxb : x ∉ Set.range b ∨ y ∉ Set.range b) : ∀ l, ∃ z ∈ R l, G.Adj v z := by
  intro l
  by_contra hl
  push Not at hl
  have hxA : x ∈ SPGT.S10.attach G (SPGT.S10.pverts R) {v} := ⟨⟨i, hx⟩, v, rfl, hvx⟩
  have hyA : y ∈ SPGT.S10.attach G (SPGT.S10.pverts R) {v} := ⟨⟨j, hy⟩, v, rfl, hvy⟩
  have := SPGT.S10.lemma_10_4 G hG R a b hR ha hb hnd {v}
    (by rintro w rfl ⟨k, hk⟩; exact hvK k hk) (singleton_connected G v)
    (fun h => absurd h hodd)
    (by
      rintro (⟨k, hk⟩ | hk | hk)
      · have h1 := hk hxA; have h2 := hk hyA
        have e1 : k = i := by
          by_contra hne; exact hR.2.1 i k (Ne.symm hne) x hx h1
        have e2 : k = j := by
          by_contra hne; exact hR.2.1 j k (Ne.symm hne) y hy h2
        exact hij (e1.symm.trans e2)
      · rcases hxa with h | h
        · exact h (hk hxA)
        · exact h (hk hyA)
      · rcases hxb with h | h
        · exact h (hk hxA)
        · exact h (hk hyA))
    l (by
      rintro z ⟨-, w, rfl, hwz⟩ hz
      exact hl z hz hwz)
  have h1 := this.1
  rw [Set.ncard_singleton] at h1
  omega
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem list_apex {G : SimpleGraph V} (hG : IsBerge G) {L : List V} (hL : IsInducedPath G L)
    (h3 : 3 ≤ L.length) {x z : V} (hx : L.head? = some x) (hz : L.getLast? = some z) {v : V}
    (hv : v ∉ L) (hadj : ∀ w ∈ L, (G.Adj v w ↔ w = x ∨ w = z)) : Even (L.length - 1) := by
  have hIP := SPGT.RR.IP_of_isInducedPath (ipM hL) x
  have hmem : ∀ t, t ≤ L.length - 1 → L.getD t x ∈ L := by
    intro t ht
    rw [SPGT.RR.getD_eq_getElem' x (by omega)]
    exact List.getElem_mem _
  have hq0 : L.getD 0 x = x := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := 0) x (by omega)
    rw [← List.head?_eq_getElem?, hx] at this
    exact (Option.some_inj.mp this).symm
  have hql : L.getD (L.length - 1) x = z := by
    have := SPGT.RR.getElem?_getD_of_lt (l := L) (i := L.length - 1) x (by omega)
    rw [← List.getLast?_eq_getElem?, hz] at this
    exact (Option.some_inj.mp this).symm
  refine SPGT.RR.apex_even hG.1 hIP (by omega) v ?_ ?_ ?_ ?_
  · intro t ht h
    exact hv (h ▸ hmem t ht)
  · rw [hq0, hadj x (by rw [← hq0]; exact hmem 0 (by omega))]
    exact Or.inl rfl
  · rw [hql, hadj z (by rw [← hql]; exact hmem _ le_rfl)]
    exact Or.inr rfl
  · intro t h0 hl hA
    rw [hadj _ (hmem t (by omega))] at hA
    rcases hA with hA | hA
    · have := hIP.inj t 0 (by omega) (by omega) (hA.trans hq0.symm)
      omega
    · have := hIP.inj t _ (by omega) le_rfl (hA.trans hql.symm)
      omega
theorem mem_dropLast_iff {l : List V} {x z : V} (hnd : l.Nodup) (hz : l.getLast? = some z) :
    x ∈ l.dropLast ↔ x ∈ l ∧ x ≠ z := by
  have hne : l ≠ [] := by rintro rfl; simp at hz
  have hl := List.dropLast_append_getLast hne
  have hz' : l.getLast hne = z := by
    rw [List.getLast?_eq_some_getLast hne] at hz; exact Option.some_inj.mp hz
  constructor
  · intro hx
    refine ⟨List.dropLast_subset _ hx, ?_⟩
    rintro rfl
    rw [← hl, List.nodup_append] at hnd
    exact hnd.2.2 _ hx _ (by simp [hz']) rfl
  · rintro ⟨hx, hxz⟩
    rw [← hl] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact hx
    · exact absurd (hx.trans hz') hxz
theorem mem_tail_iff {l : List V} {x a : V} (hnd : l.Nodup) (ha : l.head? = some a) :
    x ∈ l.tail ↔ x ∈ l ∧ x ≠ a := by
  rcases l with _ | ⟨b, l⟩
  · simp at ha
  · simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    simp only [List.tail_cons, List.mem_cons]
    have := (List.nodup_cons.mp hnd).1
    constructor
    · intro h; exact ⟨Or.inr h, fun e => this (e ▸ h)⟩
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
theorem head_dropLast {l : List V} {a : V} (h2 : 2 ≤ l.length) (ha : l.head? = some a) :
    l.dropLast.head? = some a := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp at ha
  · simp at h2
  · simpa [List.dropLast_cons_cons] using ha
theorem last_tail {l : List V} {b : V} (h2 : 2 ≤ l.length) (hb : l.getLast? = some b) :
    l.tail.getLast? = some b := by
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp at hb
  · simp at h2
  · simp only [List.tail_cons]
    rw [List.getLast?_cons] at hb
    simpa [List.getLast?_cons] using hb
theorem ip_tail {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) (h2 : 2 ≤ l.length) :
    IsInducedPath G l.tail := by
  rw [← List.drop_one]; exact ip_drop h (by omega)
theorem not_mem_range3 {x a0 a1 a2 : V} (h0 : x ≠ a0) (h1 : x ≠ a1) (h2 : x ≠ a2) :
    x ∉ Set.range ![a0, a1, a2] := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi
  · exact h0 hi.symm
  · exact h1 hi.symm
  · exact h2 hi.symm
theorem isBanister_rev {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (h : IsBanister G A C B r) : IsBanister G B C A r.reverse := by
  have h' := h
  obtain ⟨-, -, a, b, h1, h2, -⟩ := h'
  exact (ban_data h h1 h2).rev.isBanister
theorem max_rev {G : SimpleGraph V} {A C B : Set V} {r : List V}
    (hK : IsMaximalStaircase G A C B r) : IsMaximalStaircase G B C A r.reverse := by
  obtain ⟨⟨hS, hb, hl⟩, hmax⟩ := hK
  refine ⟨⟨sc_rev hS, isBanister_rev hb, by simpa using hl⟩, ?_⟩
  rintro ⟨A', C', B', r', ⟨hS', hb', hl'⟩, hA, hB, hC, hss⟩
  apply hmax
  refine ⟨B', C', A', r'.reverse, ⟨sc_rev hS', isBanister_rev hb', by simpa using hl'⟩,
    hB, hA, hC, ?_⟩
  rw [union_rev A C B] at hss; rw [union_rev A' C' B']; exact hss
structure Ctx (G : SimpleGraph V) (A C B : Set V) (r : List V) (a₀ b₀ : V) : Prop where
  hG : IsBerge G
  hK4 : ¬ AppearsIn K4 G
  hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G
  h1 : ¬ HasOneBreaker G
  hK : IsMaximalStaircase G A C B r
  hr : BanData G A C B r a₀ b₀
section ctx
variable {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
theorem Ctx.hS (c : Ctx G A C B r a₀ b₀) : IsStepConnected G A C B := c.hK.1.1
theorem Ctx.hban (c : Ctx G A C B r a₀ b₀) : IsBanister G A C B r := c.hK.1.2.1
theorem Ctx.hlen (c : Ctx G A C B r a₀ b₀) : 3 ≤ r.length - 1 := c.hK.1.2.2
theorem Ctx.hnd (c : Ctx G A C B r a₀ b₀) : ¬ SPGT.AppearsK4Nondegenerate G := not_nondeg c.hK4
theorem Ctx.hodd [Fintype V] [DecidableEq V] (c : Ctx G A C B r a₀ b₀) : Odd (r.length - 1) :=
  (banister_rung_odd G c.hG c.hprism A C B c.hS r c.hban).2
theorem Ctx.rev (c : Ctx G A C B r a₀ b₀) : Ctx G B C A r.reverse b₀ a₀ :=
  ⟨c.hG, c.hK4, c.hprism, c.h1, max_rev c.hK, c.hr.rev⟩
theorem Ctx.ne (c : Ctx G A C B r a₀ b₀) : a₀ ≠ b₀ := c.hr.ne c.hS
theorem Ctx.prism (c : Ctx G A C B r a₀ b₀) {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (hst : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂) : SPGT.IsPrism G ![r, r₁, r₂] :=
  prism_of_step c.hS c.hr hst
theorem Ctx.single [Fintype V] [DecidableEq V] (c : Ctx G A C B r a₀ b₀) {r₁ r₂ : List V}
    {a₁ b₁ a₂ b₂ : V} (hst : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂) {v : V}
    (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r)
    {i j : Fin 3} (hij : i ≠ j) {x y : V} (hx : x ∈ ![r, r₁, r₂] i) (hy : y ∈ ![r, r₁, r₂] j)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hxa : x ∉ Set.range ![a₀, a₁, a₂] ∨ y ∉ Set.range ![a₀, a₁, a₂])
    (hxb : x ∉ Set.range ![b₀, b₁, b₂] ∨ y ∉ Set.range ![b₀, b₁, b₂]) :
    ∀ l, ∃ z ∈ ![r, r₁, r₂] l, G.Adj v z := by
  have hP := c.prism hst
  refine single_nbr_all c.hG c.hnd hP (mkPrism_hd r r₁ r₂ a₀ a₁ a₂ c.hr.hd hst.r1.hd hst.r2.hd)
    (mkPrism_tl r r₁ r₂ b₀ b₁ b₂ c.hr.tl hst.r1.tl hst.r2.tl) ?_ ?_ hij hx hy hvx hvy hxa hxb
  · intro h
    have := h 0
    simp only [Matrix.cons_val_zero] at this
    exact (Nat.not_even_iff_odd.mpr c.hodd) this
  · intro i hi
    fin_cases i
    · exact hvR hi
    · exact hvS (hst.r1.mem_S c.hS hi)
    · exact hvS (hst.r2.mem_S c.hS hi)
end ctx
def W (G : SimpleGraph V) (A C B : Set V) (r : List V) (a₀ b₀ v : V) : Prop :=
  (IsMinor G A C B r a₀ b₀ v ∧ (IsLeftStar G A C B v ∨ ¬ ∀ a ∈ A, G.Adj v a) ∧
      (IsRightStar G A C B v ∨ ¬ ∀ b ∈ B, G.Adj v b)) ∨
    (IsMajor G A C B r v ∧ (IsLeftDiagonal G A C B r b₀ v ∨ IsRightDiagonal G A C B r a₀ v ∨
      IsCentral G A C B r a₀ b₀ v)) ∨
    ((IsLeftStar G A C B v ∧ ∃ x ∈ r, x ≠ a₀ ∧ G.Adj v x) ∨
      (IsRightStar G A C B v ∧ ∃ x ∈ r, x ≠ b₀ ∧ G.Adj v x))
section rev
variable {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ v : V}
theorem leftStar_rev : IsLeftStar G B C A v ↔ IsRightStar G A C B v := by
  unfold IsLeftStar IsRightStar; rw [union_rev]
theorem rightStar_rev : IsRightStar G B C A v ↔ IsLeftStar G A C B v := by
  unfold IsLeftStar IsRightStar; rw [union_rev]
theorem minor_rev : IsMinor G B C A r.reverse b₀ a₀ v ↔ IsMinor G A C B r a₀ b₀ v := by
  unfold IsMinor IsLocalStaircase
  simp only [union_rev, List.mem_reverse]
  tauto
theorem major_rev : IsMajor G B C A r.reverse v ↔ IsMajor G A C B r v := by
  unfold IsMajor
  simp only [union_rev, List.mem_reverse]
  tauto
theorem W_rev (h : W G B C A r.reverse b₀ a₀ v) : W G A C B r a₀ b₀ v := by
  unfold W at h ⊢
  rw [minor_rev, major_rev, leftStar_rev (A := A) (C := C) (B := B),
    rightStar_rev (A := A) (C := C) (B := B)] at h
  unfold IsLeftDiagonal IsRightDiagonal IsCentral at h ⊢
  simp only [union_rev, List.mem_reverse] at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | h
  · exact Or.inl ⟨h1, h3, h2⟩
  · refine Or.inr (Or.inl ⟨h1, ?_⟩)
    rcases h2 with h2 | h2 | ⟨h2, h3, h4, h5, h6⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h2
    · refine Or.inr (Or.inr ⟨h2, h3, ?_, h6, h5⟩)
      intro x hx; exact h4 x (by simp only [Set.mem_union] at hx ⊢; tauto)
  · exact Or.inr (Or.inr h.symm)
end rev
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem RungData.mono {G : SimpleGraph V} {A C B A' C' B' : Set V} {p : List V} {a b : V}
    (h : RungData G A C B p a b) (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') :
    RungData G A' C' B' p a b :=
  ⟨h.ip, h.hd, h.tl, hA h.ha, hB h.hb, fun x hx h1 h2 => hC (h.mid x hx h1 h2)⟩
section claims
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
  {a₀ b₀ : V}
theorem notComplete_of_none {X : Set V} (hX : X.Nonempty) {v : V} (h : ∀ x ∈ X, ¬ G.Adj v x) :
    ¬ ∀ x ∈ X, G.Adj v x := by
  obtain ⟨x, hx⟩ := hX; intro h'; exact h x hx (h' x hx)
theorem minor_of_noS {v : V} (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r)
    (h : ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj v s) : IsMinor G A C B r a₀ b₀ v := by
  refine ⟨hvS, hvR, Or.inr (Or.inl ?_)⟩
  rintro x ⟨hx | hx, hadj⟩
  · exact absurd hadj (h x hx)
  · exact hx
theorem minor_of_noR {v : V} (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r)
    (h : ∀ x ∈ r, ¬ G.Adj v x) : IsMinor G A C B r a₀ b₀ v := by
  refine ⟨hvS, hvR, Or.inl ?_⟩
  rintro x ⟨hx | hx, hadj⟩
  · exact hx
  · exact absurd hadj (h x hx)
theorem minor_of_Aa0 {v : V} (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r)
    (h : ∀ x ∈ r, x ≠ a₀ → ¬ G.Adj v x) (h' : ∀ s ∈ B ∪ C, ¬ G.Adj v s) :
    IsMinor G A C B r a₀ b₀ v := by
  refine ⟨hvS, hvR, Or.inr (Or.inr (Or.inl ?_))⟩
  rintro x ⟨(hx | hx) | hx, hadj⟩
  · rcases hx with hx | hx
    · exact Or.inl hx
    · exact absurd hadj (h' x (Or.inl hx))
  · exact absurd hadj (h' x (Or.inr hx))
  · by_cases hxa : x = a₀
    · exact Or.inr hxa
    · exact absurd hadj (h x hx hxa)
theorem W_minor {v : V} (h1 : IsMinor G A C B r a₀ b₀ v)
    (h2 : IsLeftStar G A C B v ∨ ¬ ∀ a ∈ A, G.Adj v a)
    (h3 : IsRightStar G A C B v ∨ ¬ ∀ b ∈ B, G.Adj v b) : W G A C B r a₀ b₀ v :=
  Or.inl ⟨h1, h2, h3⟩
theorem W_major {v : V} (h1 : IsMajor G A C B r v)
    (h2 : IsLeftDiagonal G A C B r b₀ v ∨ IsRightDiagonal G A C B r a₀ v ∨
      IsCentral G A C B r a₀ b₀ v) : W G A C B r a₀ b₀ v :=
  Or.inr (Or.inl ⟨h1, h2⟩)
theorem W_starL {v : V} (h1 : IsLeftStar G A C B v) (h2 : ∃ x ∈ r, x ≠ a₀ ∧ G.Adj v x) :
    W G A C B r a₀ b₀ v :=
  Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
theorem W_starR {v : V} (h1 : IsRightStar G A C B v) (h2 : ∃ x ∈ r, x ≠ b₀ ∧ G.Adj v x) :
    W G A C B r a₀ b₀ v :=
  Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
theorem one_breaker_of (c : Ctx G A C B r a₀ b₀) (Q : Set V)
    (hQS : ∀ q ∈ Q, q ∉ A ∪ B ∪ C) (hQr : ∀ q ∈ Q, q ∉ r)
    (hQc : StrongPerfectGraph.Main.IsConnectedSet Gᶜ Q)
    (hnA : ∃ a ∈ A, ∃ q ∈ Q, ¬ G.Adj a q) (hnB : ∃ b ∈ B, ∃ q ∈ Q, ¬ G.Adj b q)
    (hQF : ∀ q ∈ Q, ∃ x ∈ r, x ≠ a₀ ∧ x ≠ b₀ ∧ G.Adj q x)
    (hQN : ∀ q ∈ Q, ∃ s ∈ A ∪ B ∪ C, G.Adj q s) (hQa : ∀ q ∈ Q, G.Adj a₀ q)
    (hQl : ∀ q ∈ Q, ¬ IsLeftStar G A C B q) : HasOneBreaker G := by
  have hpos : 0 < r.length := List.length_pos_iff.mpr c.hr.ip.1
  have h0 := head_eq_getElem c.hr.hd hpos
  have hl := last_eq_getElem c.hr.tl hpos
  have hlen := c.hlen
  have hnd := c.hr.ip.2.1
  have r1F : r[1] ∈ {x | x ∈ r ∧ x ≠ a₀ ∧ x ≠ b₀} := by
    refine ⟨List.getElem_mem _, ?_, ?_⟩
    · rw [← h0]; intro h; have := idx_inj hnd (by omega) hpos h; omega
    · rw [← hl]; intro h; have := idx_inj hnd (by omega) (by omega) h; omega
  have r2F : r[r.length - 2] ∈ {x | x ∈ r ∧ x ≠ a₀ ∧ x ≠ b₀} := by
    refine ⟨List.getElem_mem _, ?_, ?_⟩
    · rw [← h0]; intro h; have := idx_inj hnd (by omega) hpos h; omega
    · rw [← hl]; intro h; have := idx_inj hnd (by omega) (by omega) h; omega
  have a_adj : G.Adj a₀ r[1] := by
    rw [← h0]; exact (ip_adj_iff c.hr.ip hpos (by omega)).mpr (Or.inl rfl)
  have b_adj : G.Adj b₀ r[r.length - 2] := by
    rw [← hl]; exact (ip_adj_iff c.hr.ip (by omega) (by omega)).mpr (Or.inr (by omega))
  refine ⟨A, C, B, {x | x ∈ r ∧ x ≠ a₀ ∧ x ≠ b₀}, Q, c.hS,
    ⟨?_, interior_connected c.hr.ip c.hr.hd c.hr.tl, ?_, ⟨a₀, c.hr.ls, _, r1F, a_adj⟩,
      ⟨b₀, c.hr.rs, _, r2F, b_adj⟩⟩, ⟨?_, hQc⟩, ⟨hnA, hnB⟩, ?_,
    ⟨a₀, c.hr.ls, ⟨_, r1F, a_adj⟩, hQa⟩, hQl⟩
  · rintro x ⟨hx, -, -⟩; exact c.hr.out x hx
  · rintro f ⟨hf, h1, h2⟩ s hs; exact c.hr.int f hf h1 h2 s hs
  · intro q hq hq'
    rcases hq' with h | ⟨h, -⟩
    · exact hQS q hq h
    · exact hQr q hq h
  · intro q hq
    obtain ⟨x, hx, h1, h2, h3⟩ := hQF q hq
    exact ⟨⟨x, ⟨hx, h1, h2⟩, h3⟩, hQN q hq⟩
theorem claim1 (c : Ctx G A C B r a₀ b₀) {v : V} (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r)
    (hRD : ∀ x ∈ B ∪ {a₀}, G.Adj v x) : W G A C B r a₀ b₀ v := by
  have hva : G.Adj v a₀ := hRD a₀ (Or.inr rfl)
  by_cases hAC : ∃ s ∈ A ∪ C, G.Adj v s
  · obtain ⟨s, hs, hvs⟩ := hAC
    have hsS : s ∈ A ∪ B ∪ C := by
      rcases hs with hs | hs
      · exact Or.inl (Or.inl hs)
      · exact Or.inr hs
    obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hst, hs1⟩ := sc_stepdata_of_mem c.hS hsS
    have hsb : s ≠ b₁ := by
      rintro rfl
      rcases hs with hs | hs
      · exact Set.disjoint_left.mp (sc_dAB c.hS) hs hst.r1.hb
      · exact Set.disjoint_left.mp (sc_dBC c.hS) hst.r1.hb hs
    have hmem1 : ∀ x, x ∈ r₁.dropLast ↔ x ∈ r₁ ∧ x ≠ b₁ :=
      fun x => mem_dropLast_iff hst.r1.ip.2.1 hst.r1.tl
    have key := l24 G c.hG v [a₀] r₁.dropLast r₂ a₀ a₁ a₂ (ip_single G a₀)
      (ip_dropLast hst.r1.ip (hst.r1.len c.hS)) hst.r2.ip rfl
      (head_dropLast (hst.r1.len c.hS) hst.r1.hd) hst.r2.hd
      (by
        intro x hx h; simp only [List.mem_singleton] at hx; subst hx
        exact c.hr.out _ c.hr.mem_a (hst.r1.mem_S c.hS ((hmem1 _).mp h).1))
      (by
        intro x hx h; simp only [List.mem_singleton] at hx; subst hx
        exact c.hr.out _ c.hr.mem_a (hst.r2.mem_S c.hS h))
      (fun x hx => hst.disj x ((hmem1 x).mp hx).1)
      (by
        intro x hx y hy; simp only [List.mem_singleton] at hx; subst hx
        rw [ban_rung_adj c.hS c.hr hst.r1 _ c.hr.mem_a y ((hmem1 y).mp hy).1]
        simp [c.ne])
      (by
        intro x hx y hy; simp only [List.mem_singleton] at hx; subst hx
        rw [ban_rung_adj c.hS c.hr hst.r2 _ c.hr.mem_a y hy]
        simp [c.ne])
      (by
        intro x hx y hy
        rw [hst.adj x ((hmem1 x).mp hx).1 y hy]
        have := ((hmem1 x).mp hx).2
        simp [this])
      ⟨a₀, by simp, hva⟩ ⟨s, (hmem1 s).mpr ⟨hs1, hsb⟩, hvs⟩
      ⟨b₂, hst.r2.mem_b, hRD b₂ (Or.inl hst.r2.hb)⟩
    have hA : ∃ a ∈ A, G.Adj v a := by
      rcases key with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨a₁, hst.r1.ha, h⟩
      · exact ⟨a₂, hst.r2.ha, h⟩
      · exact ⟨a₁, hst.r1.ha, h⟩
    exact W_major ⟨hvS, hvR, hA, ⟨b₂, hst.r2.hb, hRD _ (Or.inl hst.r2.hb)⟩,
      ⟨a₀, c.hr.mem_a, hva⟩⟩ (Or.inr (Or.inl ⟨hvS, hvR, hRD⟩))
  · push Not at hAC
    exact W_starR ⟨hvS, fun b hb => hRD b (Or.inl hb), hAC⟩ ⟨a₀, c.hr.mem_a, c.ne, hva⟩
theorem claim2 (c : Ctx G A C B r a₀ b₀) {v : V} (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r)
    (ha : G.Adj v a₀) (hb : G.Adj v b₀) : W G A C B r a₀ b₀ v := by
  have hva0 : v ≠ a₀ := fun h => hvR (by rw [h]; exact c.hr.mem_a)
  have hvb0 : v ≠ b₀ := fun h => hvR (by rw [h]; exact c.hr.mem_b)
  have hint : ∃ x ∈ r, x ≠ a₀ ∧ x ≠ b₀ ∧ G.Adj v x := by
    by_contra hno
    push Not at hno
    have := list_apex c.hG c.hr.ip (by have := c.hlen; omega) c.hr.hd c.hr.tl hvR
      (fun w hw => ⟨fun h => by
        by_contra h'
        push Not at h'
        exact hno w hw h'.1 h'.2 h, by rintro (rfl | rfl) <;> assumption⟩)
    exact (Nat.not_even_iff_odd.mpr c.hodd) this
  by_cases hSn : ∃ s ∈ A ∪ B ∪ C, G.Adj v s
  swap
  · push Not at hSn
    exact W_minor (minor_of_noS hvS hvR hSn)
      (Or.inr (notComplete_of_none (sc_Ane c.hS) (fun a ha => hSn a (Or.inl (Or.inl ha)))))
      (Or.inr (notComplete_of_none (sc_Bne c.hS) (fun b hb => hSn b (Or.inl (Or.inr hb)))))
  by_cases hBn : ∃ b ∈ B, G.Adj v b
  swap
  · push Not at hBn
    have hAC : ∃ x ∈ A ∪ C, G.Adj v x := by
      obtain ⟨s, (hs | hs) | hs, hvs⟩ := hSn
      · exact ⟨s, Or.inl hs, hvs⟩
      · exact absurd hvs (hBn s hs)
      · exact ⟨s, Or.inr hs, hvs⟩
    have hL := SPGT.S13.lemma_11_1 G c.hG c.hK4 A C B c.hS r c.hban a₀ b₀ c.hr.hd c.hr.tl v hvS
      hAC hBn [v, b₀] (ip_pair hb) rfl rfl
      (by
        intro x hx
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨hvS, hva0⟩
        · exact ⟨c.hr.out _ c.hr.mem_b, c.ne.symm⟩)
      (by
        intro x hx h1 h2
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2)
    exact W_starL hL ⟨b₀, c.hr.mem_b, c.ne.symm, hb⟩
  by_cases hAn : ∃ a ∈ A, G.Adj v a
  swap
  · push Not at hAn
    have c' := c.rev
    have hBC : ∃ x ∈ B ∪ C, G.Adj v x := by
      obtain ⟨s, (hs | hs) | hs, hvs⟩ := hSn
      · exact absurd hvs (hAn s hs)
      · exact ⟨s, Or.inl hs, hvs⟩
      · exact ⟨s, Or.inr hs, hvs⟩
    have hL := SPGT.S13.lemma_11_1 G c.hG c.hK4 B C A c'.hS r.reverse c'.hban b₀ a₀ c'.hr.hd
      c'.hr.tl v (by rw [union_rev]; exact hvS) hBC hAn [v, a₀] (ip_pair ha) rfl rfl
      (by
        intro x hx
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨by rw [union_rev]; exact hvS, hvb0⟩
        · exact ⟨by rw [union_rev]; exact c.hr.out _ c.hr.mem_a, c.ne⟩)
      (by
        intro x hx h1 h2
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2)
    exact W_starR (leftStar_rev.mp hL) ⟨a₀, c.hr.mem_a, c.ne, ha⟩
  have hM : IsMajor G A C B r v := ⟨hvS, hvR, hAn, hBn, ⟨a₀, c.hr.mem_a, ha⟩⟩
  by_cases hAc : ∀ a ∈ A, G.Adj v a
  · refine W_major hM (Or.inl ⟨hvS, hvR, ?_⟩)
    rintro x (hx | rfl)
    · exact hAc x hx
    · exact hb
  by_cases hBc : ∀ b ∈ B, G.Adj v b
  · refine W_major hM (Or.inr (Or.inl ⟨hvS, hvR, ?_⟩))
    rintro x (hx | rfl)
    · exact hBc x hx
    · exact ha
  exfalso
  apply c.h1
  push Not at hAc hBc
  obtain ⟨a, haA, hna⟩ := hAc
  obtain ⟨b, hbB, hnb⟩ := hBc
  refine one_breaker_of c {v} (by rintro q rfl; exact hvS) (by rintro q rfl; exact hvR)
    (singleton_connected _ v) ⟨a, haA, v, rfl, fun h => hna h.symm⟩
    ⟨b, hbB, v, rfl, fun h => hnb h.symm⟩ (by rintro q rfl; exact hint)
    (by rintro q rfl; exact hSn) (by rintro q rfl; exact ha.symm) ?_
  rintro q rfl hL
  obtain ⟨b', hb', hvb'⟩ := hBn
  exact hL.2.2 b' (Or.inl hb') hvb'
theorem claim3_step (c : Ctx G A C B r a₀ b₀) {v : V} (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r)
    (ha : G.Adj v a₀) (hb : ¬ G.Adj v b₀) (honly : ∀ x ∈ r, x ≠ a₀ → ¬ G.Adj v x)
    {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V} (hst : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂) {y : V}
    (hy : y ∈ r₁) (hya : y ≠ a₁) (hvy : G.Adj v y) : G.Adj v b₁ ∧ G.Adj v b₂ := by
  have hyS := hst.r1.mem_S c.hS hy
  have a0S : a₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_a
  have b0S : b₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_b
  have hv1 : v ∉ r₁ := fun h => hvS (hst.r1.mem_S c.hS h)
  have hv2 : v ∉ r₂ := fun h => hvS (hst.r2.mem_S c.hS h)
  have hall := c.single hst hvS hvR (i := 0) (j := 1) (by decide) (x := a₀) (y := y)
    (by simpa using c.hr.mem_a) (by simpa using hy) ha hvy
    (Or.inr (not_mem_range3 (fun e => a0S (e ▸ hyS)) hya
      (fun e => hst.disj y hy (e ▸ hst.r2.mem_a))))
    (Or.inl (not_mem_range3 c.ne (fun e => a0S (e ▸ hst.r1.mem_S c.hS hst.r1.mem_b))
      (fun e => a0S (e ▸ hst.r2.mem_S c.hS hst.r2.mem_b))))
  obtain ⟨z, hz, hvz⟩ := hall 2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
  have hnd1 := hst.r1.ip.2.1
  have hnd2 := hst.r2.ip.2.1
  have hm1 : ∀ x, x ∈ r₁.tail.reverse ↔ x ∈ r₁ ∧ x ≠ a₁ := fun x => by
    rw [List.mem_reverse]; exact mem_tail_iff hnd1 hst.r1.hd
  have hm2 : ∀ x, x ∈ r₂.tail.reverse ↔ x ∈ r₂ ∧ x ≠ a₂ := fun x => by
    rw [List.mem_reverse]; exact mem_tail_iff hnd2 hst.r2.hd
  by_cases h2 : ∃ z ∈ r₂, z ≠ a₂ ∧ G.Adj v z
  · obtain ⟨z, hz, hza, hvz⟩ := h2
    have key := l24 G c.hG v r.reverse r₁.tail.reverse r₂.tail.reverse b₀ b₁ b₂
      (ip_reverse c.hr.ip) (ip_reverse (ip_tail hst.r1.ip (hst.r1.len c.hS)))
      (ip_reverse (ip_tail hst.r2.ip (hst.r2.len c.hS)))
      (by rw [List.head?_reverse]; exact c.hr.tl)
      (by rw [List.head?_reverse]; exact last_tail (hst.r1.len c.hS) hst.r1.tl)
      (by rw [List.head?_reverse]; exact last_tail (hst.r2.len c.hS) hst.r2.tl)
      (fun x hx h => c.hr.out x (List.mem_reverse.mp hx) (hst.r1.mem_S c.hS ((hm1 x).mp h).1))
      (fun x hx h => c.hr.out x (List.mem_reverse.mp hx) (hst.r2.mem_S c.hS ((hm2 x).mp h).1))
      (fun x hx h => hst.disj x ((hm1 x).mp hx).1 ((hm2 x).mp h).1)
      (by
        intro x hx y' hy'
        rw [ban_rung_adj c.hS c.hr hst.r1 x (List.mem_reverse.mp hx) y' ((hm1 y').mp hy').1]
        have := ((hm1 y').mp hy').2
        simp [this])
      (by
        intro x hx y' hy'
        rw [ban_rung_adj c.hS c.hr hst.r2 x (List.mem_reverse.mp hx) y' ((hm2 y').mp hy').1]
        have := ((hm2 y').mp hy').2
        simp [this])
      (by
        intro x hx y' hy'
        rw [hst.adj x ((hm1 x).mp hx).1 y' ((hm2 y').mp hy').1]
        have := ((hm1 x).mp hx).2
        simp [this])
      ⟨a₀, List.mem_reverse.mpr c.hr.mem_a, ha⟩ ⟨y, (hm1 y).mpr ⟨hy, hya⟩, hvy⟩
      ⟨z, (hm2 z).mpr ⟨hz, hza⟩, hvz⟩
    rcases key with ⟨h, _⟩ | ⟨h, _⟩ | h
    · exact absurd h hb
    · exact absurd h hb
    · exact h
  · exfalso
    push Not at h2
    have hva2 : G.Adj v a₂ := by
      by_contra h; exact h2 z hz (by rintro rfl; exact h hvz) hvz
    obtain ⟨P, hP, hPh, hPl, hPm⟩ := tail_path hst.r1.ip hst.r1.hd hst.r1.tl hv1 ⟨y, hy, hya, hvy⟩
    have hvb1 : v ≠ b₁ := fun e => hv1 (e ▸ hst.r1.mem_b)
    have hstep : StepData G (A ∪ {v}) (C ∪ ∅) (B ∪ ∅) P r₂ v b₁ a₂ b₂ := by
      refine ⟨⟨hP, hPh, hPl, Or.inr rfl, Or.inl hst.r1.hb, ?_⟩,
        hst.r2.mono Set.subset_union_left Set.subset_union_left Set.subset_union_left, ?_, ?_⟩
      · intro x hx h1 h2
        rcases hPm x hx with rfl | ⟨hx1, hxa⟩
        · exact absurd rfl h1
        · exact Or.inl (hst.r1.mid x hx1 hxa h2)
      · intro x hx
        rcases hPm x hx with rfl | ⟨hx1, -⟩
        · exact hv2
        · exact hst.disj x hx1
      · intro x hx y' hy'
        rcases hPm x hx with rfl | ⟨hx1, hxa⟩
        · constructor
          · intro h
            refine Or.inl ⟨rfl, ?_⟩
            by_contra hne; exact h2 y' hy' hne h
          · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
            · exact hva2
            · exact absurd h hvb1
        · rw [hst.adj x hx1 y' hy']
          have hxv : x ≠ v := fun e => hv1 (e ▸ hx1)
          simp [hxa, hxv]
    have hN : ∀ x ∈ ({v} : Set V) ∪ ∅ ∪ ∅, x ∉ A ∪ B ∪ C := by
      intro x hx; simp only [Set.union_empty, Set.mem_singleton_iff] at hx; subst hx; exact hvS
    refine max_contra c.hK {v} ∅ ∅
      (sc_extend1 c.hS {v} ∅ ∅ hN (Set.disjoint_empty _) (Set.disjoint_empty _)
        (Set.empty_disjoint _)
        (by intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; exact hPh)
        (by intro x hx; exact absurd hx (Set.notMem_empty x))
        (by intro x hx; simp only [Set.union_empty, Set.mem_singleton_iff] at hx; subst hx
            exact mem_of_head hPh)
        hstep.isStep hst.r2.isRung)
      (ban_extend c.hr {v} ∅ ∅
        (by
          intro x hx hx'; simp only [Set.union_empty, Set.mem_singleton_iff] at hx'; subst hx'
          exact hvR hx)
        (by intro x hx; simp only [Set.mem_singleton_iff] at hx; subst hx; exact ha.symm)
        (by intro x hx; simp at hx)
        (by intro x hx; simp at hx)
        (by
          intro x hx; simp only [Set.union_empty, Set.mem_singleton_iff] at hx; subst hx
          exact fun h => hb h.symm)
        (by
          intro x hx h1 h2 s hs; simp only [Set.union_empty, Set.mem_singleton_iff] at hs
          subst hs; exact fun h => honly x hx h1 h.symm)).isBanister
      hN ⟨v, by simp⟩
theorem claim3 (c : Ctx G A C B r a₀ b₀) {v : V} (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r)
    (ha : G.Adj v a₀) (hb : ¬ G.Adj v b₀) : W G A C B r a₀ b₀ v := by
  have hva0 : v ≠ a₀ := fun h => hvR (by rw [h]; exact c.hr.mem_a)
  have hvb0 : v ≠ b₀ := fun h => hvR (by rw [h]; exact c.hr.mem_b)
  by_cases hSn : ∃ s ∈ A ∪ B ∪ C, G.Adj v s
  swap
  · push Not at hSn
    exact W_minor (minor_of_noS hvS hvR hSn)
      (Or.inr (notComplete_of_none (sc_Ane c.hS) (fun a ha => hSn a (Or.inl (Or.inl ha)))))
      (Or.inr (notComplete_of_none (sc_Bne c.hS) (fun b hb => hSn b (Or.inl (Or.inr hb)))))
  by_cases hint : ∃ x ∈ r, x ≠ a₀ ∧ G.Adj v x
  · obtain ⟨P, hP, hPh, hPl, hPm⟩ := tail_path c.hr.ip c.hr.hd c.hr.tl hvR hint
    have h112 := SPGT.S13.lemma_11_2 G c.hG c.hK4 A C B c.hS r c.hban a₀ b₀ c.hr.hd c.hr.tl v
      hvS hSn hb P hP hPh hPl
      (by
        intro x hx
        rcases hPm x hx with rfl | ⟨h1, h2⟩
        · exact ⟨hvS, hva0⟩
        · exact ⟨c.hr.out x h1, h2⟩)
      (by
        intro x hx h1 h2
        rcases hPm x hx with rfl | ⟨h3, h4⟩
        · exact absurd rfl h1
        · exact c.hr.int x h3 h4 h2)
      [v, a₀] (ip_pair ha) rfl rfl
      (by
        intro x hx
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨hvS, hvb0⟩
        · exact ⟨c.hr.out _ c.hr.mem_a, c.ne⟩)
      (by
        intro x hx h1 h2
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2)
    rcases h112 with hBc | hL
    · refine claim1 c hvS hvR ?_
      rintro x (hx | rfl)
      · exact hBc x hx
      · exact ha
    · obtain ⟨x, hx, hxa, hvx⟩ := hint
      exact W_starL hL ⟨x, hx, hxa, hvx⟩
  push Not at hint
  by_cases hBC : ∃ s ∈ B ∪ C, G.Adj v s
  swap
  · push Not at hBC
    refine W_minor (minor_of_Aa0 hvS hvR hint hBC) ?_
      (Or.inr (notComplete_of_none (sc_Bne c.hS) (fun b hb => hBC b (Or.inl hb))))
    by_cases hAc : ∀ a ∈ A, G.Adj v a
    · exact Or.inl ⟨hvS, hAc, hBC⟩
    · exact Or.inr hAc
  obtain ⟨s, hs, hvs⟩ := hBC
  have hsS : s ∈ A ∪ B ∪ C := by
    rcases hs with hs | hs
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
  obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hst, hs1⟩ := sc_stepdata_of_mem c.hS hsS
  have hsa : s ≠ a₁ := by
    rintro rfl
    rcases hs with hs | hs
    · exact Set.disjoint_left.mp (sc_dAB c.hS) hst.r1.ha hs
    · exact Set.disjoint_left.mp (sc_dAC c.hS) hst.r1.ha hs
  by_cases hex : ∃ r₁ r₂ a₁ b₁ a₂ b₂, StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂ ∧
      (∃ y ∈ r₁, y ≠ a₁ ∧ G.Adj v y) ∧ ¬ G.Adj v b₂
  · exfalso
    obtain ⟨r₁', r₂', a₁', b₁', a₂', b₂', hst', ⟨y, hy, hya, hvy⟩, hnb⟩ := hex
    exact hnb (claim3_step c hvS hvR ha hb hint hst' hy hya hvy).2
  · have h12 := claim3_step c hvS hvR ha hb hint hst hs1 hsa hvs
    have hBc : ∀ b ∈ B, G.Adj v b := by
      by_contra hn
      push Not at hn
      obtain ⟨b', hb', hnb'⟩ := hn
      obtain ⟨r₁', r₂', a₁', b₁', a₂', b₂', hst', h1, h2⟩ :=
        sc_split_B c.hS (G.Adj v) hst.r1.hb hb' h12.1 hnb'
      exact hex ⟨r₁', r₂', a₁', b₁', a₂', b₂', hst', ⟨b₁', hst'.r1.mem_b,
        (hst'.r1.ne c.hS).symm, h1⟩, h2⟩
    refine claim1 c hvS hvR ?_
    rintro x (hx | rfl)
    · exact hBc x hx
    · exact ha
theorem claim4 (c : Ctx G A C B r a₀ b₀) {v : V} (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r)
    (ha : ¬ G.Adj v a₀) (hb : ¬ G.Adj v b₀) : W G A C B r a₀ b₀ v := by
  have hva0 : v ≠ a₀ := fun h => hvR (by rw [h]; exact c.hr.mem_a)
  have hvb0 : v ≠ b₀ := fun h => hvR (by rw [h]; exact c.hr.mem_b)
  have a0S : a₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_a
  have b0S : b₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_b
  by_cases hSn : ∃ s ∈ A ∪ B ∪ C, G.Adj v s
  swap
  · push Not at hSn
    exact W_minor (minor_of_noS hvS hvR hSn)
      (Or.inr (notComplete_of_none (sc_Ane c.hS) (fun a ha => hSn a (Or.inl (Or.inl ha)))))
      (Or.inr (notComplete_of_none (sc_Bne c.hS) (fun b hb => hSn b (Or.inl (Or.inr hb)))))
  by_cases hrn : ∃ x ∈ r, G.Adj v x
  · obtain ⟨x, hx, hvx⟩ := hrn
    have hxa : x ≠ a₀ := fun e => ha (e ▸ hvx)
    have hxb : x ≠ b₀ := fun e => hb (e ▸ hvx)
    by_cases hL : IsLeftStar G A C B v
    · exact W_starL hL ⟨x, hx, hxa, hvx⟩
    by_cases hR : IsRightStar G A C B v
    · exact W_starR hR ⟨x, hx, hxb, hvx⟩
    have c' := c.rev
    obtain ⟨P, hP, hPh, hPl, hPm⟩ := tail_path c.hr.ip c.hr.hd c.hr.tl hvR ⟨x, hx, hxa, hvx⟩
    obtain ⟨Q, hQ, hQh, hQl, hQm⟩ := tail_path c'.hr.ip c'.hr.hd c'.hr.tl
      (by simpa using hvR) ⟨x, List.mem_reverse.mpr hx, hxb, hvx⟩
    have hPout : ∀ y ∈ P, y ∉ A ∪ B ∪ C ∧ y ≠ a₀ := by
      intro y hy
      rcases hPm y hy with rfl | ⟨h1, h2⟩
      · exact ⟨hvS, hva0⟩
      · exact ⟨c.hr.out y h1, h2⟩
    have hPint : ∀ y ∈ P, y ≠ v → y ≠ b₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj y s := by
      intro y hy h1 h2
      rcases hPm y hy with rfl | ⟨h3, h4⟩
      · exact absurd rfl h1
      · exact c.hr.int y h3 h4 h2
    have hQout : ∀ y ∈ Q, y ∉ A ∪ B ∪ C ∧ y ≠ b₀ := by
      intro y hy
      rcases hQm y hy with rfl | ⟨h1, h2⟩
      · exact ⟨hvS, hvb0⟩
      · exact ⟨c.hr.out y (List.mem_reverse.mp h1), h2⟩
    have hQint : ∀ y ∈ Q, y ≠ v → y ≠ a₀ → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj y s := by
      intro y hy h1 h2
      rcases hQm y hy with rfl | ⟨h3, h4⟩
      · exact absurd rfl h1
      · exact c.hr.int y (List.mem_reverse.mp h3) h2 h4
    have hBc := (SPGT.S13.lemma_11_2 G c.hG c.hK4 A C B c.hS r c.hban a₀ b₀ c.hr.hd c.hr.tl v
      hvS hSn hb P hP hPh hPl hPout hPint Q hQ hQh hQl hQout hQint).resolve_right hL
    have hAc := (SPGT.S13.lemma_11_2 G c.hG c.hK4 B C A c'.hS r.reverse c'.hban b₀ a₀ c'.hr.hd
      c'.hr.tl v (by rw [union_rev]; exact hvS) (by rw [union_rev]; exact hSn) ha Q hQ hQh hQl
      (fun y hy => by rw [union_rev]; exact hQout y hy)
      (fun y hy h1 h2 s hs => hQint y hy h1 h2 s (by rw [union_rev] at hs; exact hs))
      P hP hPh hPl (fun y hy => by rw [union_rev]; exact hPout y hy)
      (fun y hy h1 h2 s hs => hPint y hy h1 h2 s (by rw [union_rev] at hs; exact hs))).resolve_right
      (fun h => hR (leftStar_rev.mp h))
    obtain ⟨a, haA⟩ := sc_Ane c.hS
    obtain ⟨b, hbB⟩ := sc_Bne c.hS
    refine W_major ⟨hvS, hvR, ⟨a, haA, hAc a haA⟩, ⟨b, hbB, hBc b hbB⟩, ⟨x, hx, hvx⟩⟩
      (Or.inr (Or.inr ⟨hvS, hvR, ?_, ha, hb⟩))
    rintro y (hy | hy)
    · exact hAc y hy
    · exact hBc y hy
  push Not at hrn
  refine W_minor (minor_of_noR hvS hvR hrn) ?_ ?_
  · by_cases hAc : ∀ a ∈ A, G.Adj v a
    · refine Or.inl ⟨hvS, hAc, ?_⟩
      intro s hs hvs
      have hsS : s ∈ A ∪ B ∪ C := by
        rcases hs with hs | hs
        · exact Or.inl (Or.inr hs)
        · exact Or.inr hs
      obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hst, hs1⟩ := sc_stepdata_of_mem c.hS hsS
      have hsa : s ≠ a₁ := by
        rintro rfl
        rcases hs with hs | hs
        · exact Set.disjoint_left.mp (sc_dAB c.hS) hst.r1.ha hs
        · exact Set.disjoint_left.mp (sc_dAC c.hS) hst.r1.ha hs
      obtain ⟨z, hz, hvz⟩ := c.single hst hvS hvR (i := 1) (j := 2) (by decide) (x := s) (y := a₂)
        (by simpa using hs1) (by simpa using hst.r2.mem_a) hvs (hAc a₂ hst.r2.ha)
        (Or.inl (not_mem_range3 (fun e => a0S (e ▸ hsS)) hsa
          (fun e => hst.disj s hs1 (e ▸ hst.r2.mem_a))))
        (Or.inr (not_mem_range3 (fun e => b0S (e ▸ hst.r2.mem_S c.hS hst.r2.mem_a))
          (fun e => hst.disj _ hst.r1.mem_b (e ▸ hst.r2.mem_a)) (hst.r2.ne c.hS))) 0
      exact hrn z (by simpa using hz) hvz
    · exact Or.inr hAc
  · by_cases hBc : ∀ b ∈ B, G.Adj v b
    · refine Or.inl ⟨hvS, hBc, ?_⟩
      intro s hs hvs
      have hsS : s ∈ A ∪ B ∪ C := by
        rcases hs with hs | hs
        · exact Or.inl (Or.inl hs)
        · exact Or.inr hs
      obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hst, hs1⟩ := sc_stepdata_of_mem c.hS hsS
      have hsb : s ≠ b₁ := by
        rintro rfl
        rcases hs with hs | hs
        · exact Set.disjoint_left.mp (sc_dAB c.hS) hs hst.r1.hb
        · exact Set.disjoint_left.mp (sc_dBC c.hS) hst.r1.hb hs
      obtain ⟨z, hz, hvz⟩ := c.single hst hvS hvR (i := 1) (j := 2) (by decide) (x := s) (y := b₂)
        (by simpa using hs1) (by simpa using hst.r2.mem_b) hvs (hBc b₂ hst.r2.hb)
        (Or.inr (not_mem_range3 (fun e => a0S (e ▸ hst.r2.mem_S c.hS hst.r2.mem_b))
          (fun e => hst.disj _ hst.r1.mem_a (e ▸ hst.r2.mem_b)) (hst.r2.ne c.hS).symm))
        (Or.inl (not_mem_range3 (fun e => b0S (e ▸ hsS)) hsb
          (fun e => hst.disj s hs1 (e ▸ hst.r2.mem_b)))) 0
      exact hrn z (by simpa using hz) hvz
    · exact Or.inr hBc
theorem W_all (c : Ctx G A C B r a₀ b₀) {v : V} (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r) :
    W G A C B r a₀ b₀ v := by
  by_cases ha : G.Adj v a₀
  · by_cases hb : G.Adj v b₀
    · exact claim2 c hvS hvR ha hb
    · exact claim3 c hvS hvR ha hb
  · by_cases hb : G.Adj v b₀
    · exact W_rev (claim3 c.rev (by rw [union_rev]; exact hvS) (by simpa using hvR) hb ha)
    · exact claim4 c hvS hvR ha hb
end claims
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
section excl
variable {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ v : V}
theorem major_not_minor (hS : IsStepConnected G A C B) (hr : BanData G A C B r a₀ b₀)
    (hM : IsMajor G A C B r v) : ¬ IsMinor G A C B r a₀ b₀ v := by
  rintro ⟨-, -, hloc⟩
  obtain ⟨-, -, ⟨a, ha, hva⟩, ⟨b, hb, hvb⟩, ⟨x, hx, hvx⟩⟩ := hM
  have haX : a ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj v x} := ⟨Or.inl (Or.inl (Or.inl ha)), hva⟩
  have hbX : b ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj v x} := ⟨Or.inl (Or.inl (Or.inr hb)), hvb⟩
  have hxX : x ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj v x} := ⟨Or.inr hx, hvx⟩
  rcases hloc with h | h | h | h
  · exact hr.out x hx (h hxX)
  · exact hr.out a (h haX) (Or.inl (Or.inl ha))
  · rcases h hbX with h | h
    · exact Set.disjoint_left.mp (sc_dAB hS) h hb
    · exact hr.out _ hr.mem_a (by rw [Set.mem_singleton_iff.mp h] at hb; exact Or.inl (Or.inr hb))
  · rcases h haX with h | h
    · exact Set.disjoint_left.mp (sc_dAB hS) ha h
    · exact hr.out _ hr.mem_b (by rw [Set.mem_singleton_iff.mp h] at ha; exact Or.inl (Or.inl ha))
theorem star_not_minor (hS : IsStepConnected G A C B) (hr : BanData G A C B r a₀ b₀)
    (hs : (IsLeftStar G A C B v ∧ ∃ x ∈ r, x ≠ a₀ ∧ G.Adj v x) ∨
      (IsRightStar G A C B v ∧ ∃ x ∈ r, x ≠ b₀ ∧ G.Adj v x)) :
    ¬ IsMinor G A C B r a₀ b₀ v := by
  rintro ⟨-, -, hloc⟩
  rcases hs with ⟨hL, x, hx, hxa, hvx⟩ | ⟨hR, x, hx, hxb, hvx⟩
  · obtain ⟨a, ha⟩ := sc_Ane hS
    have haX : a ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj v x} :=
      ⟨Or.inl (Or.inl (Or.inl ha)), hL.2.1 a ha⟩
    have hxX : x ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj v x} := ⟨Or.inr hx, hvx⟩
    rcases hloc with h | h | h | h
    · exact hr.out x hx (h hxX)
    · exact hr.out a (h haX) (Or.inl (Or.inl ha))
    · rcases h hxX with h | h
      · exact hr.out x hx (Or.inl (Or.inl h))
      · exact hxa h
    · rcases h haX with h | h
      · exact Set.disjoint_left.mp (sc_dAB hS) ha h
      · exact hr.out _ hr.mem_b (by rw [Set.mem_singleton_iff.mp h] at ha; exact Or.inl (Or.inl ha))
  · obtain ⟨b, hb⟩ := sc_Bne hS
    have hbX : b ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj v x} :=
      ⟨Or.inl (Or.inl (Or.inr hb)), hR.2.1 b hb⟩
    have hxX : x ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj v x} := ⟨Or.inr hx, hvx⟩
    rcases hloc with h | h | h | h
    · exact hr.out x hx (h hxX)
    · exact hr.out b (h hbX) (Or.inl (Or.inr hb))
    · rcases h hbX with h | h
      · exact Set.disjoint_left.mp (sc_dAB hS) h hb
      · exact hr.out _ hr.mem_a (by rw [Set.mem_singleton_iff.mp h] at hb; exact Or.inl (Or.inr hb))
    · rcases h hxX with h | h
      · exact hr.out x hx (Or.inl (Or.inr h))
      · exact hxb h
theorem star_not_major
    (hs : (IsLeftStar G A C B v ∧ ∃ x ∈ r, x ≠ a₀ ∧ G.Adj v x) ∨
      (IsRightStar G A C B v ∧ ∃ x ∈ r, x ≠ b₀ ∧ G.Adj v x)) :
    ¬ IsMajor G A C B r v := by
  rintro ⟨-, -, ⟨a, ha, hva⟩, ⟨b, hb, hvb⟩, -⟩
  rcases hs with ⟨hL, -⟩ | ⟨hR, -⟩
  · exact hL.2.2 b (Or.inl hb) hvb
  · exact hR.2.2 a (Or.inl ha) hva
end excl
theorem main_12_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (a₀ b₀ : V)
    (hK : IsMaximalStaircase G A C B r)
    (ha₀ : r.head? = some a₀) (hb₀ : r.getLast? = some b₀)
    (v : V) (hvS : v ∉ A ∪ B ∪ C) (hvR : v ∉ r) :
    let minor := IsMinor G A C B r a₀ b₀ v
    let major := IsMajor G A C B r v
    let star := (IsLeftStar G A C B v ∧ ∃ x ∈ r, x ≠ a₀ ∧ G.Adj v x) ∨
      (IsRightStar G A C B v ∧ ∃ x ∈ r, x ≠ b₀ ∧ G.Adj v x)
    ((minor ∧ ¬ major ∧ ¬ star) ∨ (¬ minor ∧ major ∧ ¬ star) ∨
        (¬ minor ∧ ¬ major ∧ star)) ∧
      (minor →
        (IsLeftStar G A C B v ∨ ¬ ∀ a ∈ A, G.Adj v a) ∧
        (IsRightStar G A C B v ∨ ¬ ∀ b ∈ B, G.Adj v b)) ∧
      (major →
        IsLeftDiagonal G A C B r b₀ v ∨ IsRightDiagonal G A C B r a₀ v ∨
          IsCentral G A C B r a₀ b₀ v) := by
  have hr := ban_data hK.1.2.1 ha₀ hb₀
  have c : Ctx G A C B r a₀ b₀ := ⟨hG, hK4, hprism, h1, hK, hr⟩
  have hS := c.hS
  have hW := W_all c hvS hvR
  intro minor major star
  rcases hW with ⟨hm, hc1, hc2⟩ | ⟨hM, hd⟩ | hs
  · exact ⟨Or.inl ⟨hm, fun h => major_not_minor hS hr h hm, fun h => star_not_minor hS hr h hm⟩,
      fun _ => ⟨hc1, hc2⟩, fun h => absurd hm (major_not_minor hS hr h)⟩
  · exact ⟨Or.inr (Or.inl ⟨major_not_minor hS hr hM, hM, fun h => star_not_major h hM⟩),
      fun h => absurd h (major_not_minor hS hr hM), fun _ => hd⟩
  · exact ⟨Or.inr (Or.inr ⟨star_not_minor hS hr hs, star_not_major hs, hs⟩),
      fun h => absurd h (star_not_minor hS hr hs), fun h => absurd h (star_not_major hs)⟩
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem idx_eq_iff {l : List V} (hnd : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    {x : V} (hx : l[j] = x) : l[i] = x ↔ i = j := by
  subst hx
  exact ⟨fun h => idx_inj hnd hi hj h, fun h => by subst h; rfl⟩
theorem cycle_even {G : SimpleGraph V} (hG : IsBerge G) {P Q : List V} (hP : IsInducedPath G P)
    (hQ : IsInducedPath G Q) (hd : ∀ x ∈ P, x ∉ Q) {p1 pn q1 qm : V}
    (h1 : P.head? = some p1) (h2 : P.getLast? = some pn) (h3 : Q.head? = some q1)
    (h4 : Q.getLast? = some qm)
    (hc : ∀ x ∈ P, ∀ y ∈ Q, G.Adj x y ↔ (x = pn ∧ y = q1) ∨ (x = p1 ∧ y = qm))
    (hlen : 4 ≤ P.length + Q.length) : Even (P.length + Q.length) := by
  have hPp : 0 < P.length := List.length_pos_iff.mpr hP.1
  have hQp : 0 < Q.length := List.length_pos_iff.mpr hQ.1
  have e1 := head_eq_getElem h1 hPp
  have e2 := last_eq_getElem h2 hPp
  have e3 := head_eq_getElem h3 hQp
  have e4 := last_eq_getElem h4 hQp
  have hIP := SPGT.RR.IP_of_isInducedPath (ipM hP) p1
  have hIQ := SPGT.RR.IP_of_isInducedPath (ipM hQ) q1
  have gP : ∀ t (ht : t < P.length), P.getD t p1 = P[t] :=
    fun t ht => SPGT.RR.getD_eq_getElem' p1 ht
  have gQ : ∀ t (ht : t < Q.length), Q.getD t q1 = Q[t] :=
    fun t ht => SPGT.RR.getD_eq_getElem' q1 ht
  have hH := SPGT.RR.hole_of_append hIP hIQ
    (by
      intro i j hi hj h
      rw [gP i (by omega), gQ j (by omega)] at h
      have hq : Q[j]'(by omega) ∈ Q := List.getElem_mem _
      rw [← h] at hq
      exact hd _ (List.getElem_mem _) hq)
    (by
      intro i j hi hj
      rw [gP i (by omega), gQ j (by omega), hc _ (List.getElem_mem _) _ (List.getElem_mem _),
        idx_eq_iff hP.2.1 (by omega) (by omega) e2, idx_eq_iff hQ.2.1 (by omega) hQp e3,
        idx_eq_iff hP.2.1 (by omega) hPp e1, idx_eq_iff hQ.2.1 (by omega) (by omega) e4])
    (by omega)
  have := hH.even hG.1
  have e : P.length - 1 + (Q.length - 1) + 2 = P.length + Q.length := by omega
  rwa [e] at this
theorem list_connected {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) :
    StrongPerfectGraph.Main.IsConnectedSet G {x | x ∈ P} := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  refine seg_connected hP _ 0 (P.length - 1) ?_ ?_
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := exists_index hx
    exact ⟨t, ht, by omega, by omega, rfl⟩
  · intro t ht _ _; exact List.getElem_mem ht
theorem path_in_set [Fintype V] {G : SimpleGraph V} {F : Set V}
    (hF : StrongPerfectGraph.Main.IsConnectedSet G F) {u w : V} (hu : u ∈ F) (hw : w ∈ F) :
    ∃ P : List V, IsInducedPath G P ∧ P.head? = some u ∧ P.getLast? = some w ∧
      ∀ x ∈ P, x ∈ F := by
  classical
  let T : Finset V := Finset.univ.filter (fun x => x ∈ F)
  have hT : ∀ x, x ∈ T ↔ x ∈ F := fun x => by simp [T]
  let f : G.induce F →g SPGT.RR.Hgraph G T :=
    ⟨fun x => x.1, fun {x y} hxy => ⟨by simpa [SimpleGraph.induce_adj] using hxy,
      (hT _).mpr x.2, (hT _).mpr y.2⟩⟩
  have hr : (SPGT.RR.Hgraph G T).Reachable u w := (hF u hu w hw).map f
  obtain ⟨ℓ, q, hq, h0, hℓ, hqT⟩ := SPGT.RR.exists_induced_path G T ((hT u).mpr hu) ((hT w).mpr hw) hr
  refine ⟨(List.range (ℓ + 1)).map q, ipO (SPGT.RR.isInducedPath_of_IP hq), ?_, ?_, ?_⟩
  · rw [List.head?_eq_getElem?]; simp [h0]
  · rw [List.getLast?_eq_getElem?]; simp [hℓ]
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact (hT _).mp (hqT t (by omega))
theorem ip_append {G : SimpleGraph V} {l₁ l₂ : List V} (h1 : IsInducedPath G l₁)
    (h2 : IsInducedPath G l₂) (hd : ∀ x ∈ l₁, x ∉ l₂)
    (hadj : ∀ x ∈ l₁, ∀ y ∈ l₂, G.Adj x y ↔ (l₁.getLast? = some x ∧ l₂.head? = some y)) :
    IsInducedPath G (l₁ ++ l₂) := by
  have hp1 : 0 < l₁.length := List.length_pos_iff.mpr h1.1
  have hp2 : 0 < l₂.length := List.length_pos_iff.mpr h2.1
  refine ⟨by simp [h1.1], ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨h1.2.1, h2.2.1, fun x hx y hy e => hd x hx (e ▸ hy)⟩
  · have key : ∀ i j (hi : i < l₁.length) (hj : j < l₂.length),
        G.Adj l₁[i] l₂[j] ↔ (i + 1 = l₁.length ∧ j = 0) := by
      intro i j hi hj
      rw [hadj _ (List.getElem_mem hi) _ (List.getElem_mem hj), List.getLast?_eq_getElem?,
        List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : l₁.length - 1 < l₁.length),
        List.getElem?_eq_getElem hp2, Option.some_inj, Option.some_inj]
      constructor
      · rintro ⟨e1, e2⟩
        have := idx_inj h1.2.1 (by omega) hi e1
        have := idx_inj h2.2.1 hp2 hj e2
        omega
      · rintro ⟨e1, e2⟩
        subst e2
        refine ⟨?_, rfl⟩
        congr 1; omega
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 l₁.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 l₁.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact h1.2.2 ⟨i, hil⟩ ⟨j, hjl⟩
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ _ hil (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ _ hjl (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      have := h2.2.2 ⟨i - l₁.length, by omega⟩ ⟨j - l₁.length, by omega⟩
      simp only [List.get_eq_getElem] at this
      rw [this]; omega
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem mem_take_idx {l : List V} {n : ℕ} {x : V} :
    x ∈ l.take n ↔ ∃ t, ∃ ht : t < l.length, t < n ∧ l[t] = x := by
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := exists_index hx
    simp only [List.length_take] at ht
    exact ⟨t, by omega, by omega, by simp [List.getElem_take]⟩
  · rintro ⟨t, ht, htn, rfl⟩
    have h' : t < (l.take n).length := by simp; omega
    have h := List.getElem_mem h'
    simpa [List.getElem_take] using h
theorem mem_drop_idx {l : List V} {n : ℕ} {x : V} :
    x ∈ l.drop n ↔ ∃ t, ∃ ht : t < l.length, n ≤ t ∧ l[t] = x := by
  constructor
  · intro hx
    obtain ⟨t, ht, rfl⟩ := exists_index hx
    simp only [List.length_drop] at ht
    exact ⟨n + t, by omega, by omega, by simp [List.getElem_drop]⟩
  · rintro ⟨t, ht, htn, rfl⟩
    have h' : t - n < (l.drop n).length := by simp; omega
    have h := List.getElem_mem h'
    rw [List.getElem_drop] at h
    have e : n + (t - n) = t := by omega
    simp only [e] at h
    exact h
theorem head_take {l : List V} {n : ℕ} {x : V} (hn : 0 < n) (h : l.head? = some x) :
    (l.take n).head? = some x := by
  rw [List.head?_take]; simp [Nat.pos_iff_ne_zero.mp hn, h]
theorem last_take {l : List V} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).getLast? = some l[i] := by
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_take]
  have e : min (i + 1) l.length - 1 = i := by omega
  rw [e, List.getElem?_take]
  simp [hi]
theorem head_drop {l : List V} {i : ℕ} (hi : i < l.length) :
    (l.drop i).head? = some l[i] := by
  rw [List.head?_drop]; simp [hi]
theorem last_drop {l : List V} {i : ℕ} (hi : i < l.length) {x : V} (h : l.getLast? = some x) :
    (l.drop i).getLast? = some x := by
  rw [List.getLast?_drop]; simp only [show ¬ l.length ≤ i by omega, if_false]; exact h
def PA (G : SimpleGraph V) (A C : Set V) (r : List V) (a₀ : V) (F : Set V) : Prop :=
  (∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s) ∧ ∃ f ∈ F, ∃ y ∈ r, y ≠ a₀ ∧ G.Adj f y
def O122 (G : SimpleGraph V) (A C B : Set V) (r : List V) (a₀ b₀ : V) (F : Set V) : Prop :=
  (∃ v ∈ F, IsMajor G A C B r v) ∨
    (∃ R : List V, IsBanister G A C B R ∧ (∀ x ∈ R, x ∈ F) ∧ ∀ x ∈ R, ∀ y ∈ r, ¬ G.Adj x y) ∨
    (∃ (R : List V) (u w : V), IsInducedPath G R ∧ R.head? = some u ∧ R.getLast? = some w ∧
      (∀ x ∈ R, x ∈ F) ∧ IsLeftStar G A C B u ∧ (∃ y ∈ r, y ≠ a₀ ∧ G.Adj w y) ∧
      ∀ x ∈ R, x ≠ u → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) ∨
    (∃ (R : List V) (u w : V), IsInducedPath G R ∧ R.head? = some u ∧ R.getLast? = some w ∧
      (∀ x ∈ R, x ∈ F) ∧ IsRightStar G A C B u ∧ (∃ y ∈ r, y ≠ b₀ ∧ G.Adj w y) ∧
      ∀ x ∈ R, x ≠ u → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s)
section basics
variable {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
theorem O122_mono {F F' : Set V} (h : F ⊆ F') (hO : O122 G A C B r a₀ b₀ F) :
    O122 G A C B r a₀ b₀ F' := by
  rcases hO with ⟨v, hv, h1⟩ | ⟨R, h1, h2, h3⟩ | ⟨R, u, w, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨R, u, w, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨v, h hv, h1⟩
  · exact Or.inr (Or.inl ⟨R, h1, fun x hx => h (h2 x hx), h3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨R, u, w, h1, h2, h3, fun x hx => h (h4 x hx), h5, h6, h7⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨R, u, w, h1, h2, h3, fun x hx => h (h4 x hx), h5, h6, h7⟩))
theorem O122_rev {F : Set V} (hO : O122 G B C A r.reverse b₀ a₀ F) :
    O122 G A C B r a₀ b₀ F := by
  rcases hO with ⟨v, hv, h1⟩ | ⟨R, h1, h2, h3⟩ | ⟨R, u, w, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨R, u, w, h1, h2, h3, h4, h5, h6, h7⟩
  · exact Or.inl ⟨v, hv, major_rev.mp h1⟩
  · refine Or.inr (Or.inl ⟨R.reverse, isBanister_rev h1, fun x hx => h2 x (List.mem_reverse.mp hx),
      fun x hx y hy => h3 x (List.mem_reverse.mp hx) y (List.mem_reverse.mpr hy)⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨R, u, w, h1, h2, h3, h4, leftStar_rev.mp h5, ?_, ?_⟩))
    · obtain ⟨y, hy, hyb, hwy⟩ := h6
      exact ⟨y, List.mem_reverse.mp hy, hyb, hwy⟩
    · intro x hx hxu s hs
      exact h7 x hx hxu s (by rw [union_rev]; exact hs)
  · refine Or.inr (Or.inr (Or.inl ⟨R, u, w, h1, h2, h3, h4, rightStar_rev.mp h5, ?_, ?_⟩))
    · obtain ⟨y, hy, hyb, hwy⟩ := h6
      exact ⟨y, List.mem_reverse.mp hy, hyb, hwy⟩
    · intro x hx hxu s hs
      exact h7 x hx hxu s (by rw [union_rev]; exact hs)
theorem PA_rev {F : Set V} : PA G B C r.reverse b₀ F ↔
    ((∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s) ∧ ∃ f ∈ F, ∃ y ∈ r, y ≠ b₀ ∧ G.Adj f y) := by
  unfold PA; simp only [List.mem_reverse]
theorem nonlocal_of (hS : IsStepConnected G A C B) (hr : BanData G A C B r a₀ b₀) {F : Set V}
    (h : ¬ IsLocalStaircase A C B r a₀ b₀
      {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ ∃ f ∈ F, G.Adj f x}) :
    PA G A C r a₀ F ∨ PA G B C r.reverse b₀ F := by
  rw [PA_rev]
  by_contra hc
  simp only [PA, not_or, not_and, not_exists] at hc
  obtain ⟨h1, h2⟩ := hc
  apply h
  by_cases hAC : ∃ f ∈ F, ∃ s ∈ A ∪ C, G.Adj f s
  · have hP2 := h1 hAC
    by_cases hBC : ∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s
    · have hQ2 := h2 hBC
      left
      rintro x ⟨hx | hx, f, hf, hfx⟩
      · exact hx
      · by_cases hxa : x = a₀
        · subst hxa
          exact absurd hfx (hQ2 f hf x hx (hr.ne hS))
        · exact absurd hfx (hP2 f hf x hx hxa)
    · right; right; left
      rintro x ⟨hx | hx, f, hf, hfx⟩
      · rcases hx with (hx | hx) | hx
        · exact Or.inl hx
        · exact absurd ⟨f, hf, x, Or.inl hx, hfx⟩ hBC
        · exact absurd ⟨f, hf, x, Or.inr hx, hfx⟩ hBC
      · by_contra hxa
        exact hP2 f hf x hx (fun e => hxa (Or.inr e)) hfx
  · by_cases hBC : ∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s
    · have hQ2 := h2 hBC
      right; right; right
      rintro x ⟨hx | hx, f, hf, hfx⟩
      · rcases hx with (hx | hx) | hx
        · exact absurd ⟨f, hf, x, Or.inl hx, hfx⟩ hAC
        · exact Or.inl hx
        · exact absurd ⟨f, hf, x, Or.inr hx, hfx⟩ hAC
      · by_contra hxb
        exact hQ2 f hf x hx (fun e => hxb (Or.inr e)) hfx
    · right; left
      rintro x ⟨hx | hx, f, hf, hfx⟩
      · rcases hx with (hx | hx) | hx
        · exact absurd ⟨f, hf, x, Or.inl hx, hfx⟩ hAC
        · exact absurd ⟨f, hf, x, Or.inl hx, hfx⟩ hBC
        · exact absurd ⟨f, hf, x, Or.inr hx, hfx⟩ hAC
      · exact hx
theorem ban_S_adj (hr : BanData G A C B r a₀ b₀) {y s : V} (hy : y ∈ r) (hs : s ∈ A ∪ B ∪ C) :
    G.Adj s y ↔ (y = a₀ ∧ s ∈ A) ∨ (y = b₀ ∧ s ∈ B) := by
  constructor
  · intro h
    by_cases hya : y = a₀
    · subst hya; exact Or.inl ⟨rfl, (hr.a_adj hs).mp h.symm⟩
    by_cases hyb : y = b₀
    · subst hyb; exact Or.inr ⟨rfl, (hr.b_adj hs).mp h.symm⟩
    · exact absurd h.symm (hr.int y hy hya hyb s hs)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ((hr.a_adj hs).mpr h).symm
    · exact ((hr.b_adj hs).mpr h).symm
theorem StepData.rev {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (h : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂) :
    StepData G B C A r₁.reverse r₂.reverse b₁ a₁ b₂ a₂ := by
  refine ⟨rung_rev h.r1, rung_rev h.r2, fun x hx hx' =>
    h.disj x (List.mem_reverse.mp hx) (List.mem_reverse.mp hx'), ?_⟩
  intro x hx y hy
  rw [h.adj x (List.mem_reverse.mp hx) y (List.mem_reverse.mp hy)]
  tauto
end basics
section ext
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
theorem ext_AB (c : Ctx G A C B r a₀ b₀) {T : List V} {aT bT : V}
    (hT : RungData G A C B T aT bT) {f : List V} (hf : IsInducedPath G f)
    (hout : ∀ x ∈ f, x ∉ A ∪ B ∪ C ∧ x ∉ r) {h l : V} (hh : f.head? = some h)
    (hl : f.getLast? = some l) (hne : h ≠ l)
    (hr : ∀ x ∈ f, ∀ y ∈ r, G.Adj x y ↔ (x = h ∧ y = a₀) ∨ (x = l ∧ y = b₀))
    (hTa : ∀ x ∈ f, ∀ y ∈ T, G.Adj x y ↔ (x = h ∧ y = aT) ∨ (x = l ∧ y = bT)) : False := by
  have hhf : h ∈ f := mem_of_head hh
  have hlf : l ∈ f := mem_of_last hl
  set NC : Set V := {x | x ∈ f ∧ x ≠ h ∧ x ≠ l} with hNC
  have hmem : ∀ x, x ∈ ({h} : Set V) ∪ {l} ∪ NC ↔ x ∈ f := by
    intro x
    simp only [Set.mem_union, Set.mem_singleton_iff, hNC, Set.mem_setOf_eq]
    constructor
    · rintro ((rfl | rfl) | ⟨hx, -⟩)
      · exact hhf
      · exact hlf
      · exact hx
    · intro hx
      by_cases e1 : x = h
      · exact Or.inl (Or.inl e1)
      by_cases e2 : x = l
      · exact Or.inl (Or.inr e2)
      · exact Or.inr ⟨hx, e1, e2⟩
  have hN : ∀ x ∈ ({h} : Set V) ∪ {l} ∪ NC, x ∉ A ∪ B ∪ C := fun x hx => (hout x ((hmem x).mp hx)).1
  have hrd : RungData G (A ∪ {h}) (C ∪ NC) (B ∪ {l}) f h l :=
    ⟨hf, hh, hl, Or.inr rfl, Or.inr rfl, fun x hx h1 h2 => Or.inr ⟨hx, h1, h2⟩⟩
  have hst : StepData G (A ∪ {h}) (C ∪ NC) (B ∪ {l}) f T h l aT bT :=
    ⟨hrd, hT.mono Set.subset_union_left Set.subset_union_left Set.subset_union_left,
      fun x hx hxT => (hout x hx).1 (hT.mem_S c.hS hxT), hTa⟩
  have dAB : Disjoint ({h} : Set V) {l} := Set.disjoint_singleton.mpr hne
  have dAC : Disjoint ({h} : Set V) NC := by
    rw [Set.disjoint_left]; rintro x rfl ⟨-, h1, -⟩; exact h1 rfl
  have dBC : Disjoint ({l} : Set V) NC := by
    rw [Set.disjoint_left]; rintro x rfl ⟨-, -, h2⟩; exact h2 rfl
  refine max_contra c.hK {h} {l} NC
    (sc_extend1 c.hS {h} {l} NC hN dAB dAC dBC
      (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hh)
      (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hl)
      (fun x hx => (hmem x).mp hx) hst.isStep hT.isRung)
    (ban_extend c.hr {h} {l} NC
      (fun x hx hx' => (hout x ((hmem x).mp hx')).2 hx)
      (by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]
        exact ((hr h hhf a₀ c.hr.mem_a).mpr (Or.inl ⟨rfl, rfl⟩)).symm)
      (by
        intro x hx hax
        have hxf : x ∈ f := (hmem x).mp (by
          rcases hx with hx | hx
          · exact Or.inl (Or.inr hx)
          · exact Or.inr hx)
        have hxh : x ≠ h := by
          rcases hx with hx | hx
          · rw [Set.mem_singleton_iff.mp hx]; exact hne.symm
          · exact hx.2.1
        rcases (hr x hxf a₀ c.hr.mem_a).mp hax.symm with ⟨e, -⟩ | ⟨-, e⟩
        · exact hxh e
        · exact c.ne e)
      (by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]
        exact ((hr l hlf b₀ c.hr.mem_b).mpr (Or.inr ⟨rfl, rfl⟩)).symm)
      (by
        intro x hx hbx
        have hxf : x ∈ f := (hmem x).mp (by
          rcases hx with hx | hx
          · exact Or.inl (Or.inl hx)
          · exact Or.inr hx)
        have hxl : x ≠ l := by
          rcases hx with hx | hx
          · rw [Set.mem_singleton_iff.mp hx]; exact hne
          · exact hx.2.2
        rcases (hr x hxf b₀ c.hr.mem_b).mp hbx.symm with ⟨-, e⟩ | ⟨e, -⟩
        · exact c.ne e.symm
        · exact hxl e)
      (by
        intro x hx h1 h2 s hs hxs
        rcases (hr s ((hmem s).mp hs) x hx).mp hxs.symm with ⟨-, e⟩ | ⟨-, e⟩
        · exact h1 e
        · exact h2 e)).isBanister
    hN ⟨h, Or.inl (Or.inl rfl)⟩
theorem ext_A (c : Ctx G A C B r a₀ b₀) {T₁ T₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (hst : StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂) {f : List V} (hf : IsInducedPath G f)
    (hout : ∀ x ∈ f, x ∉ A ∪ B ∪ C ∧ x ∉ r) {h : V} (hh : f.head? = some h)
    (hha0 : G.Adj h a₀) (hha1 : G.Adj h a₁)
    (hr : ∀ x ∈ f, ∀ y ∈ r, G.Adj x y → x = h ∧ y = a₀)
    (hT1 : ∀ x ∈ f, ∀ y ∈ T₁, G.Adj x y → x = h ∧ y = a₁)
    (hT2 : ∀ x ∈ f, ∀ y ∈ T₂, y ≠ a₂ → G.Adj x y → f.getLast? = some x)
    (hnbr : ∃ x y, f.getLast? = some x ∧ y ∈ T₂ ∧ y ≠ a₂ ∧ G.Adj x y) : False := by
  obtain ⟨l, y, hl, hy, hya, hly⟩ := hnbr
  have hhf : h ∈ f := mem_of_head hh
  have h2pos : 0 < T₂.length := List.length_pos_iff.mpr hst.r2.ip.1
  have e0 := head_eq_getElem hst.r2.hd h2pos
  obtain ⟨j0, hj0, rfl⟩ := exists_index hy
  obtain ⟨m, hm, hlm, hmax⟩ := exists_max_idx T₂ (G.Adj l) ⟨j0, hj0, hly⟩
  have hj0m : j0 ≤ m := by by_contra hc; exact hmax j0 hj0 (by omega) hly
  have hj00 : j0 ≠ 0 := by rintro rfl; exact hya e0
  have hm1 : 1 ≤ m := by omega
  have hdrop : ∀ z ∈ T₂.drop m, z ∈ T₂ ∧ z ≠ a₂ := by
    intro z hz
    obtain ⟨t, ht, htm, rfl⟩ := mem_drop_idx.mp hz
    refine ⟨List.getElem_mem ht, ?_⟩
    rw [← e0]; intro e; have := idx_inj hst.r2.ip.2.1 ht h2pos e; omega
  have hfS : ∀ x ∈ f, ∀ z ∈ T₂, x ≠ z := fun x hx z hz e =>
    (hout x hx).1 (hst.r2.mem_S c.hS (e ▸ hz))
  have hQ : IsInducedPath G (f ++ T₂.drop m) := by
    refine ip_append hf (ip_drop hst.r2.ip hm) (fun x hx hx' => hfS x hx x (hdrop x hx').1 rfl) ?_
    intro x hx z hz
    rw [head_drop hm]
    obtain ⟨t, ht, htm, rfl⟩ := mem_drop_idx.mp hz
    constructor
    · intro hxz
      have hlx := hT2 x hx _ (List.getElem_mem ht) (hdrop _ hz).2 hxz
      rw [hl] at hlx
      have e := Option.some_inj.mp hlx
      subst e
      have htm' : t = m := by
        by_contra hne; exact hmax t ht (by omega) hxz
      subst htm'
      exact ⟨hl, rfl⟩
    · rintro ⟨hlx, hz'⟩
      rw [hl] at hlx
      have e := Option.some_inj.mp hlx
      subst e
      rw [Option.some_inj] at hz'
      rw [← hz']; exact hlm
  have hQh : (f ++ T₂.drop m).head? = some h := by
    rw [List.head?_append, hh]; rfl
  have hQl : (f ++ T₂.drop m).getLast? = some b₂ := by
    rw [List.getLast?_append, last_drop hm hst.r2.tl]; rfl
  set NC : Set V := {x | x ∈ f ∧ x ≠ h} with hNC
  have hmem : ∀ x, x ∈ ({h} : Set V) ∪ ∅ ∪ NC ↔ x ∈ f := by
    intro x
    simp only [Set.union_empty, Set.mem_union, Set.mem_singleton_iff, hNC, Set.mem_setOf_eq]
    constructor
    · rintro (rfl | ⟨hx, -⟩)
      · exact hhf
      · exact hx
    · intro hx
      by_cases e1 : x = h
      · exact Or.inl e1
      · exact Or.inr ⟨hx, e1⟩
  have hN : ∀ x ∈ ({h} : Set V) ∪ ∅ ∪ NC, x ∉ A ∪ B ∪ C := fun x hx => (hout x ((hmem x).mp hx)).1
  have hrd : RungData G (A ∪ {h}) (C ∪ NC) (B ∪ ∅) (f ++ T₂.drop m) h b₂ := by
    refine ⟨hQ, hQh, hQl, Or.inr rfl, Or.inl hst.r2.hb, ?_⟩
    intro x hx h1 h2
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inr ⟨hx, h1⟩
    · exact Or.inl (hst.r2.mid x (hdrop x hx).1 (hdrop x hx).2 h2)
  have hsd : StepData G (A ∪ {h}) (C ∪ NC) (B ∪ ∅) (f ++ T₂.drop m) T₁ h b₂ a₁ b₁ := by
    refine ⟨hrd, hst.r1.mono Set.subset_union_left Set.subset_union_left Set.subset_union_left,
      ?_, ?_⟩
    · intro x hx hx1
      rcases List.mem_append.mp hx with hx | hx
      · exact (hout x hx).1 (hst.r1.mem_S c.hS hx1)
      · exact hst.disj x hx1 (hdrop x hx).1
    · intro x hx z hz
      rcases List.mem_append.mp hx with hx | hx
      · constructor
        · intro hxz
          exact Or.inl (hT1 x hx z hz hxz)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, -⟩)
          · exact hha1
          · exact absurd (hst.r2.mem_S c.hS hst.r2.mem_b) (hout _ hx).1
      · have hxh : x ≠ h := fun e => (hout h hhf).1 (e ▸ hst.r2.mem_S c.hS (hdrop x hx).1)
        rw [G.adj_comm, hst.adj z hz x (hdrop x hx).1]
        have := (hdrop x hx).2
        constructor
        · rintro (⟨-, e⟩ | ⟨e1, e2⟩)
          · exact absurd e this
          · exact Or.inr ⟨e2, e1⟩
        · rintro (⟨e, -⟩ | ⟨e1, e2⟩)
          · exact absurd e hxh
          · exact Or.inr ⟨e2, e1⟩
  refine max_contra c.hK {h} ∅ NC
    (sc_extend1 c.hS {h} ∅ NC hN (Set.disjoint_empty _)
      (by rw [Set.disjoint_left]; rintro x rfl ⟨-, h1⟩; exact h1 rfl)
      (Set.empty_disjoint _)
      (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hQh)
      (by intro x hx; exact absurd hx (Set.notMem_empty x))
      (fun x hx => List.mem_append_left _ ((hmem x).mp hx)) hsd.isStep hst.r1.isRung)
    (ban_extend c.hr {h} ∅ NC
      (fun x hx hx' => (hout x ((hmem x).mp hx')).2 hx)
      (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hha0.symm)
      (by
        rintro x (hx | ⟨hxf, hxh⟩) hax
        · exact absurd hx (Set.notMem_empty x)
        · exact hxh (hr x hxf a₀ c.hr.mem_a hax.symm).1)
      (by intro x hx; exact absurd hx (Set.notMem_empty x))
      (by
        intro x hx hbx
        have hxf : x ∈ f := (hmem x).mp (by
          rcases hx with hx | hx
          · exact Or.inl (Or.inl hx)
          · exact Or.inr hx)
        exact c.ne (hr x hxf b₀ c.hr.mem_b hbx.symm).2.symm)
      (by
        intro x hx h1 h2 s hs hxs
        exact h1 (hr s ((hmem s).mp hs) x hx hxs.symm).2)).isBanister
    hN ⟨h, Or.inl (Or.inl rfl)⟩
end ext
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
structure PS (G : SimpleGraph V) (A C B : Set V) (r : List V) (a₀ b₀ : V) (P : List V)
    (f1 fk : V) : Prop where
  c : Ctx G A C B r a₀ b₀
  ip : IsInducedPath G P
  hd : P.head? = some f1
  tl : P.getLast? = some fk
  out : ∀ x ∈ P, x ∉ A ∪ B ∪ C ∧ x ∉ r
  n1 : ∃ s ∈ A ∪ C, G.Adj f1 s
  nk : ∃ y ∈ r, y ≠ a₀ ∧ G.Adj fk y
  u1 : ∀ x ∈ P, x ≠ f1 → ∀ s ∈ A ∪ C, ¬ G.Adj x s
  u2 : ∀ x ∈ P, x ≠ fk → ∀ y ∈ r, y ≠ a₀ → ¬ G.Adj x y
  min : ∀ l : List V, IsInducedPath G l → (∀ x ∈ l, x ∈ P) → (∃ x ∈ P, x ∉ l) →
    ¬ (PA G A C r a₀ {x | x ∈ l} ∨ PA G B C r.reverse b₀ {x | x ∈ l})
theorem even_of_odd_pred {n : ℕ} (h : Odd (n - 1)) (hn : 1 ≤ n) : Even n := by
  obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩
section claim1
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
  {P : List V} {f1 fk : V}
theorem PS.rung_even (p : PS G A C B r a₀ b₀ P f1 fk) {T : List V} {aT bT : V}
    (hT : RungData G A C B T aT bT) : Even T.length :=
  even_of_odd_pred ((banister_rung_odd G p.c.hG p.c.hprism A C B p.c.hS r p.c.hban).1 T hT.isRung)
    (by have := hT.len p.c.hS; omega)
theorem PS.r_even (p : PS G A C B r a₀ b₀ P f1 fk) : Even r.length :=
  even_of_odd_pred p.c.hodd (by have := p.c.hlen; omega)
theorem subA (p : PS G A C B r a₀ b₀ P f1 fk) (hAc : ∀ a ∈ A, G.Adj f1 a) {i0 : ℕ}
    (hi0 : i0 < P.length)
    (hminI : ∀ t, ∀ ht : t < P.length, t < i0 → ∀ s ∈ B ∪ C, ¬ G.Adj P[t] s)
    (hR0 : ∀ x ∈ P.take (i0 + 1), ∀ y ∈ r, ¬ G.Adj x y)
    {T₁ T₂ : List V} {a₁ b₁ a₂ b₂ : V} (hst : StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂) {y : V}
    (hy : y ∈ T₁) (hya : y ≠ a₁) (hfy : G.Adj P[i0] y) :
    1 ≤ i0 ∧ G.Adj P[i0] b₁ ∧ G.Adj P[i0] b₂ := by
  have c := p.c
  have hf1 : f1 ∈ P.take (i0 + 1) := mem_of_head (head_take (by omega) p.hd)
  have hfi : P[i0] ∈ P.take (i0 + 1) := mem_take_idx.mpr ⟨i0, hi0, by omega, rfl⟩
  have hR := c.prism hst
  have a0S : a₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_a
  have b0S : b₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_b
  have ha1att : a₁ ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {x | x ∈ P.take (i0 + 1)} :=
    ⟨⟨1, by simpa using hst.r1.mem_a⟩, f1, hf1, hAc a₁ hst.r1.ha⟩
  have ha2att : a₂ ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {x | x ∈ P.take (i0 + 1)} :=
    ⟨⟨2, by simpa using hst.r2.mem_a⟩, f1, hf1, hAc a₂ hst.r2.ha⟩
  have hyatt : y ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {x | x ∈ P.take (i0 + 1)} :=
    ⟨⟨1, by simpa using hy⟩, P[i0], hfi, hfy⟩
  have h104 := SPGT.S10.lemma_10_4 G c.hG ![r, T₁, T₂] ![a₀, a₁, a₂] ![b₀, b₁, b₂] hR
    (mkPrism_hd r T₁ T₂ a₀ a₁ a₂ c.hr.hd hst.r1.hd hst.r2.hd)
    (mkPrism_tl r T₁ T₂ b₀ b₁ b₂ c.hr.tl hst.r1.tl hst.r2.tl) c.hnd {x | x ∈ P.take (i0 + 1)}
    (by
      intro v hv ⟨i, hi⟩
      have hvP := (p.out v (List.mem_of_mem_take hv))
      fin_cases i
      · exact hvP.2 (by simpa using hi)
      · exact hvP.1 (hst.r1.mem_S c.hS (by simpa using hi))
      · exact hvP.1 (hst.r2.mem_S c.hS (by simpa using hi)))
    (list_connected (ip_take p.ip (by omega)))
    (fun h => absurd h (not_all_even hR c.hprism))
    (by
      rintro (⟨i, hi⟩ | hi | hi)
      · fin_cases i
        · have := hi ha1att
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Set.mem_setOf_eq] at this
          exact c.hr.out a₁ this (hst.r1.mem_S c.hS hst.r1.mem_a)
        · have := hi ha2att
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
            Set.mem_setOf_eq] at this
          exact hst.disj a₂ this hst.r2.mem_a
        · have := hi ha1att
          simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Set.mem_setOf_eq] at this
          exact hst.disj a₁ hst.r1.mem_a this
      · exact not_mem_range3 (fun (e : y = a₀) => a0S (e ▸ hst.r1.mem_S c.hS hy)) hya
          (fun e => hst.disj y hy (e ▸ hst.r2.mem_a)) (hi hyatt)
      · exact not_mem_range3 (fun (e : a₁ = b₀) => b0S (e ▸ hst.r1.mem_S c.hS hst.r1.mem_a)) (hst.r1.ne c.hS)
          (fun e => hst.disj a₁ hst.r1.mem_a (e ▸ hst.r2.mem_b)) (hi ha1att))
    0 (by
      rintro x ⟨-, f, hf, hfx⟩ hx0
      exact hR0 f hf x (by simpa using hx0) hfx)
  obtain ⟨hcard, hatt⟩ := h104
  have hi1 : 1 ≤ i0 := by
    by_contra h0
    have hsub : {x | x ∈ P.take (i0 + 1)} ⊆ ({f1} : Set V) := by
      intro x hx
      obtain ⟨t, ht, hti, rfl⟩ := mem_take_idx.mp hx
      have : t = 0 := by omega
      subst this
      exact head_eq_getElem p.hd ht
    have := Set.ncard_le_ncard hsub (Set.finite_singleton f1)
    rw [Set.ncard_singleton] at this
    omega
  refine ⟨hi1, ?_, ?_⟩
  · have hy' := hyatt
    rw [hatt] at hy'
    obtain ⟨i, hi, hyi⟩ := hy'
    fin_cases i
    · exact absurd rfl hi
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hyi
      rcases hyi with e | e
      · exact absurd e hya
      · rw [← e]; exact hfy
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at hyi
      rcases hyi with e | e
      · exact absurd (e ▸ hst.r2.mem_a) (hst.disj y hy)
      · exact absurd (e ▸ hst.r2.mem_b) (hst.disj y hy)
  · have hb2 : b₂ ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂])
        {x | x ∈ P.take (i0 + 1)} := by
      rw [hatt]; exact ⟨2, by decide, Or.inr rfl⟩
    obtain ⟨-, f, hf, hfb⟩ := hb2
    obtain ⟨t, ht, hti, rfl⟩ := mem_take_idx.mp hf
    have : t = i0 := by
      by_contra hne
      exact hminI t ht (by omega) b₂ (Or.inl hst.r2.hb) hfb
    subst this
    exact hfb
theorem claim1b (p : PS G A C B r a₀ b₀ P f1 fk) (hk : 2 ≤ P.length) (hAc : ∀ a ∈ A, G.Adj f1 a)
    {i0 : ℕ} (hi0 : i0 < P.length) (hBi0 : ∃ s ∈ B ∪ C, G.Adj P[i0] s)
    (hminI : ∀ t, ∀ ht : t < P.length, t < i0 → ∀ s ∈ B ∪ C, ¬ G.Adj P[t] s)
    (hR0 : ∃ x ∈ P.take (i0 + 1), ∃ y ∈ r, G.Adj x y) : False := by
  have c := p.c
  have hpos : 0 < P.length := by omega
  have e0 : P[0] = f1 := head_eq_getElem p.hd hpos
  have ek : P[P.length - 1] = fk := last_eq_getElem p.tl hpos
  have hf1k : f1 ≠ fk := head_ne_last_of_len p.ip.2.1 hk p.hd p.tl
  have hf1P : f1 ∈ P := mem_of_head p.hd
  have hfkP : fk ∈ P := mem_of_last p.tl
  have a0S : a₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_a
  have b0S : b₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_b
  have hi0k : i0 = P.length - 1 := by
    by_contra hne
    apply p.min (P.take (i0 + 1)) (ip_take p.ip (by omega)) (fun x hx => List.mem_of_mem_take hx)
      ⟨fk, hfkP, ?_⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hR0
      by_cases hya : y = a₀
      · right; rw [PA_rev]
        exact ⟨⟨P[i0], mem_take_idx.mpr ⟨i0, hi0, by omega, rfl⟩, hBi0⟩,
          ⟨x, hx, y, hy, by rw [hya]; exact c.ne, hxy⟩⟩
      · left
        exact ⟨⟨f1, mem_of_head (head_take (by omega) p.hd), p.n1⟩, ⟨x, hx, y, hy, hya, hxy⟩⟩
    · intro hfk
      obtain ⟨t, ht, hti, he⟩ := mem_take_idx.mp hfk
      rw [← ek] at he
      have := idx_inj p.ip.2.1 ht (by omega) he
      omega
  subst hi0k
  have hfkB : ∃ s ∈ B ∪ C, G.Adj fk s := by rw [← ek]; exact hBi0
  have hnoBC : ∀ x ∈ P, x ≠ fk → ∀ s ∈ B ∪ C, ¬ G.Adj x s := by
    intro x hx hxk s hs h
    obtain ⟨t, ht, rfl⟩ := exists_index hx
    have : t ≠ P.length - 1 := by rintro rfl; exact hxk ek
    exact hminI t ht (by omega) s hs h
  have hmt : ∀ x, x ∈ P.tail ↔ x ∈ P ∧ x ≠ f1 := fun x => mem_tail_iff p.ip.2.1 p.hd
  have htail : ∀ x ∈ P, x ≠ f1 → ∀ y ∈ r, y ≠ b₀ → ¬ G.Adj x y := by
    intro x hx hxf y hy hyb hxy
    apply p.min P.tail (ip_tail p.ip hk) (fun z hz => ((hmt z).mp hz).1)
      ⟨f1, hf1P, fun h => ((hmt f1).mp h).2 rfl⟩
    right; rw [PA_rev]
    exact ⟨⟨fk, (hmt fk).mpr ⟨hfkP, hf1k.symm⟩, hfkB⟩, ⟨x, (hmt x).mpr ⟨hx, hxf⟩, y, hy, hyb, hxy⟩⟩
  have hfk_r : ∀ y ∈ r, G.Adj fk y → y = b₀ := by
    intro y hy h; by_contra hyb; exact htail fk hfkP hf1k.symm y hy hyb h
  have hfkb0 : G.Adj fk b₀ := by
    obtain ⟨y, hy, -, hfy⟩ := p.nk
    have := hfk_r y hy hfy; subst this; exact hfy
  have hf1_r : ∀ y ∈ r, G.Adj f1 y → y = a₀ := by
    intro y hy h; by_contra hya; exact p.u2 f1 hf1P hf1k y hy hya h
  have hmid_r : ∀ x ∈ P, x ≠ f1 → x ≠ fk → ∀ y ∈ r, ¬ G.Adj x y := by
    intro x hx h1 h2 y hy
    by_cases hya : y = a₀
    · subst hya; exact htail x hx h1 _ hy c.ne
    · exact p.u2 x hx h2 y hy hya
  have hf1_S : ∀ s ∈ A ∪ B ∪ C, G.Adj f1 s → s ∈ A := by
    rintro s ((hs | hs) | hs) h
    · exact hs
    · exact absurd h (hnoBC f1 hf1P hf1k s (Or.inl hs))
    · exact absurd h (hnoBC f1 hf1P hf1k s (Or.inr hs))
  have hfk_S : ∀ s ∈ A ∪ B ∪ C, G.Adj fk s → s ∈ B := by
    rintro s ((hs | hs) | hs) h
    · exact absurd h (p.u1 fk hfkP hf1k.symm s (Or.inl hs))
    · exact hs
    · exact absurd h (p.u1 fk hfkP hf1k.symm s (Or.inr hs))
  have hmid_S : ∀ x ∈ P, x ≠ f1 → x ≠ fk → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s := by
    rintro x hx h1 h2 s ((hs | hs) | hs)
    · exact p.u1 x hx h1 s (Or.inl hs)
    · exact hnoBC x hx h2 s (Or.inl hs)
    · exact p.u1 x hx h1 s (Or.inr hs)
  have rf1 : ∀ {T : List V} {aT bT : V}, RungData G A C B T aT bT → ∀ y ∈ T,
      (G.Adj f1 y ↔ y = aT) := by
    intro T aT bT hT y hy
    constructor
    · intro h; exact (hT.memA_iff c.hS hy).mp (hf1_S y (hT.mem_S c.hS hy) h)
    · rintro rfl; exact hAc _ hT.ha
  have rfk : ∀ {T : List V} {aT bT : V}, RungData G A C B T aT bT → ∀ y ∈ T,
      G.Adj fk y → y = bT := by
    intro T aT bT hT y hy h
    exact (hT.memB_iff c.hS hy).mp (hfk_S y (hT.mem_S c.hS hy) h)
  have hPS : ∀ x ∈ P, ∀ s ∈ A ∪ B ∪ C, x ≠ s := fun x hx s hs e => (p.out x hx).1 (e ▸ hs)
  have hholeT : ∀ {T : List V} {aT bT : V}, RungData G A C B T aT bT → G.Adj fk bT →
      Even P.length := by
    intro T aT bT hT hfb
    have hTp := hT.len c.hS
    have := cycle_even c.hG p.ip (ip_reverse hT.ip)
      (fun x hx hx' => hPS x hx x (hT.mem_S c.hS (List.mem_reverse.mp hx')) rfl) p.hd p.tl
      (by rw [List.head?_reverse]; exact hT.tl) (by rw [List.getLast?_reverse]; exact hT.hd)
      (by
        intro x hx y hy
        rw [List.mem_reverse] at hy
        by_cases hx1 : x = f1
        · subst hx1
          rw [rf1 hT y hy]
          constructor
          · intro h; exact Or.inr ⟨rfl, h⟩
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact absurd h hf1k
            · exact h
        by_cases hxk : x = fk
        · subst hxk
          constructor
          · intro h; exact Or.inl ⟨rfl, rfk hT y hy h⟩
          · rintro (⟨-, h⟩ | ⟨h, -⟩)
            · rw [h]; exact hfb
            · exact absurd h.symm hf1k
        · constructor
          · intro h; exact absurd h (hmid_S x hx hx1 hxk y (hT.mem_S c.hS hy))
          · rintro (⟨h, -⟩ | ⟨h, -⟩)
            · exact absurd h hxk
            · exact absurd h hx1)
      (by simp only [List.length_reverse]; omega)
    rw [List.length_reverse] at this
    exact (Nat.even_add.mp this).mpr (p.rung_even hT)
  obtain ⟨s, hs, hfs⟩ := hfkB
  have hsS : s ∈ A ∪ B ∪ C := by
    rcases hs with hs | hs
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
  obtain ⟨T₁, T₂, a₁, b₁, a₂, b₂, hst, hsT⟩ := sc_stepdata_of_mem c.hS hsS
  have hfkb1 : G.Adj fk b₁ := by
    have := (hst.r1.memB_iff c.hS hsT).mp (hfk_S s hsS hfs)
    rw [← this]; exact hfs
  have hPeven := hholeT hst.r1 hfkb1
  have hf1a0 : G.Adj f1 a₀ := by
    by_contra hna
    have ha1S : a₁ ∈ A ∪ B ∪ C := Or.inl (Or.inl hst.r1.ha)
    have hip' : IsInducedPath G (a₁ :: P) := by
      refine ip_cons p.ip (fun h => (p.out a₁ h).1 ha1S) ?_
      intro x hx
      rw [p.hd]
      by_cases hx1 : x = f1
      · subst hx1; exact ⟨fun _ => rfl, fun _ => (hAc a₁ hst.r1.ha).symm⟩
      · exact ⟨fun h => absurd h.symm (p.u1 x hx hx1 a₁ (Or.inl hst.r1.ha)),
          fun h => absurd (Option.some_inj.mp h).symm hx1⟩
    have := cycle_even c.hG hip' (ip_reverse c.hr.ip)
      (by
        intro x hx hx'
        rw [List.mem_reverse] at hx'
        rcases List.mem_cons.mp hx with rfl | hx
        · exact c.hr.out x hx' ha1S
        · exact (p.out x hx).2 hx')
      rfl (by rw [List.getLast?_cons, p.tl])
      (by rw [List.head?_reverse]; exact c.hr.tl) (by rw [List.getLast?_reverse]; exact c.hr.hd)
      (by
        intro x hx y hy
        rw [List.mem_reverse] at hy
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [ban_S_adj c.hr hy ha1S]
          have ha1B : x ∉ B := fun h => Set.disjoint_left.mp (sc_dAB c.hS) hst.r1.ha h
          have hxk : x ≠ fk := fun e => (p.out fk hfkP).1 (e ▸ ha1S)
          constructor
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact Or.inr ⟨rfl, h⟩
            · exact absurd h ha1B
          · rintro (⟨h, -⟩ | ⟨-, h⟩)
            · exact absurd h hxk
            · exact Or.inl ⟨h, hst.r1.ha⟩
        · have hxa : x ≠ a₁ := hPS x hx a₁ ha1S
          by_cases hx1 : x = f1
          · subst hx1
            constructor
            · intro h
              have := hf1_r y hy h
              subst this; exact absurd h hna
            · rintro (⟨h, -⟩ | ⟨h, -⟩)
              · exact absurd h hf1k
              · exact absurd h hxa
          by_cases hxk : x = fk
          · subst hxk
            constructor
            · intro h; exact Or.inl ⟨rfl, hfk_r y hy h⟩
            · rintro (⟨-, h⟩ | ⟨h, -⟩)
              · rw [h]; exact hfkb0
              · exact absurd h hxa
          · constructor
            · intro h; exact absurd h (hmid_r x hx hx1 hxk y hy)
            · rintro (⟨h, -⟩ | ⟨h, -⟩)
              · exact absurd h hxk
              · exact absurd h hxa)
      (by simp only [List.length_cons, List.length_reverse]; have := c.hlen; omega)
    simp only [List.length_cons, List.length_reverse] at this
    have hre := p.r_even
    have h1 : Even (P.length + 1) := by
      rw [Nat.even_add] at this ⊢; rw [Nat.even_add] at this; tauto
    rw [Nat.even_add_one] at h1
    exact h1 hPeven
  have hb2 : ∀ {T₁ T₂ : List V} {a₁ b₁ a₂ b₂ : V}, StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂ →
      G.Adj fk b₁ → G.Adj fk b₂ := by
    intro T₁ T₂ a₁ b₁ a₂ b₂ hst hfb1
    by_contra hnb
    have hip2 : IsInducedPath G (b₀ :: T₂.reverse) := by
      refine ip_cons (ip_reverse hst.r2.ip)
        (fun h => c.hr.out b₀ c.hr.mem_b (hst.r2.mem_S c.hS (List.mem_reverse.mp h))) ?_
      intro x hx
      rw [List.mem_reverse] at hx
      rw [List.head?_reverse, hst.r2.tl, c.hr.b_adj (hst.r2.mem_S c.hS hx),
        hst.r2.memB_iff c.hS hx]
      exact ⟨fun h => by rw [h], fun h => (Option.some_inj.mp h).symm⟩
    have hT2p := hst.r2.len c.hS
    have := cycle_even c.hG p.ip hip2
      (by
        intro x hx hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · exact (p.out x hx).2 c.hr.mem_b
        · exact (p.out x hx).1 (hst.r2.mem_S c.hS (List.mem_reverse.mp hx')))
      p.hd p.tl rfl
      (by
        rw [List.getLast?_cons, List.getLast?_reverse, hst.r2.hd])
      (by
        intro x hx y hy
        have hb0a2 : b₀ ≠ a₂ := fun e => b0S (e ▸ hst.r2.mem_S c.hS hst.r2.mem_a)
        rcases List.mem_cons.mp hy with rfl | hy
        · by_cases hx1 : x = f1
          · subst hx1
            constructor
            · intro h; exact absurd (hf1_r _ c.hr.mem_b h).symm c.ne
            · rintro (⟨h, -⟩ | ⟨-, h⟩)
              · exact absurd h hf1k
              · exact absurd h hb0a2
          by_cases hxk : x = fk
          · subst hxk
            exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => hfkb0⟩
          · constructor
            · intro h; exact absurd h (hmid_r x hx hx1 hxk _ c.hr.mem_b)
            · rintro (⟨h, -⟩ | ⟨h, -⟩)
              · exact absurd h hxk
              · exact absurd h hx1
        · rw [List.mem_reverse] at hy
          have hyb0 : y ≠ b₀ := fun e => b0S (e ▸ hst.r2.mem_S c.hS hy)
          by_cases hx1 : x = f1
          · subst hx1
            rw [rf1 hst.r2 y hy]
            constructor
            · intro h; exact Or.inr ⟨rfl, h⟩
            · rintro (⟨h, -⟩ | ⟨-, h⟩)
              · exact absurd h hf1k
              · exact h
          by_cases hxk : x = fk
          · subst hxk
            constructor
            · intro h
              have := rfk hst.r2 y hy h
              subst this; exact absurd h hnb
            · rintro (⟨-, h⟩ | ⟨h, -⟩)
              · exact absurd h hyb0
              · exact absurd h hx1
          · constructor
            · intro h; exact absurd h (hmid_S x hx hx1 hxk y (hst.r2.mem_S c.hS hy))
            · rintro (⟨h, -⟩ | ⟨h, -⟩)
              · exact absurd h hxk
              · exact absurd h hx1)
      (by simp only [List.length_cons, List.length_reverse]; omega)
    simp only [List.length_cons, List.length_reverse] at this
    have h2 := p.rung_even hst.r2
    have h3 : Even (P.length + T₂.length) := Nat.even_add.mpr (by tauto)
    rw [← add_assoc, Nat.even_add_one] at this
    exact this h3
  have hBc : ∀ b ∈ B, G.Adj fk b := by
    by_contra hn
    push Not at hn
    obtain ⟨b', hb', hnb'⟩ := hn
    obtain ⟨T₁', T₂', a₁', b₁', a₂', b₂', hst', h1, h2⟩ :=
      sc_split_B c.hS (G.Adj fk) hst.r1.hb hb' hfkb1 hnb'
    exact h2 (hb2 hst' h1)
  refine ext_AB c hst.r1 p.ip p.out p.hd p.tl hf1k ?_ ?_
  · intro x hx y hy
    by_cases hx1 : x = f1
    · subst hx1
      constructor
      · intro h; exact Or.inl ⟨rfl, hf1_r y hy h⟩
      · rintro (⟨-, rfl⟩ | ⟨h, -⟩)
        · exact hf1a0
        · exact absurd h hf1k
    by_cases hxk : x = fk
    · subst hxk
      constructor
      · intro h; exact Or.inr ⟨rfl, hfk_r y hy h⟩
      · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
        · exact absurd h.symm hf1k
        · exact hfkb0
    · constructor
      · intro h; exact absurd h (hmid_r x hx hx1 hxk y hy)
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact absurd h hx1
        · exact absurd h hxk
  · intro x hx y hy
    by_cases hx1 : x = f1
    · subst hx1
      rw [rf1 hst.r1 y hy]
      constructor
      · intro h; exact Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · exact absurd h hf1k
    by_cases hxk : x = fk
    · subst hxk
      constructor
      · intro h; exact Or.inr ⟨rfl, rfk hst.r1 y hy h⟩
      · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
        · exact absurd h.symm hf1k
        · exact hBc _ hst.r1.hb
    · constructor
      · intro h; exact absurd h (hmid_S x hx hx1 hxk y (hst.r1.mem_S c.hS hy))
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact absurd h hx1
        · exact absurd h hxk
theorem claim1_122 (p : PS G A C B r a₀ b₀ P f1 fk) (hk : 2 ≤ P.length)
    (hAc : ∀ a ∈ A, G.Adj f1 a) : O122 G A C B r a₀ b₀ {x | x ∈ P} := by
  have c := p.c
  have hpos : 0 < P.length := by omega
  have e0 : P[0] = f1 := head_eq_getElem p.hd hpos
  have hf1P : f1 ∈ P := mem_of_head p.hd
  by_cases hBC : ∃ x ∈ P, ∃ s ∈ B ∪ C, G.Adj x s
  swap
  · push Not at hBC
    refine Or.inr (Or.inr (Or.inl ⟨P, f1, fk, p.ip, p.hd, p.tl, fun x hx => hx,
      ⟨(p.out f1 hf1P).1, hAc, hBC f1 hf1P⟩, p.nk, ?_⟩))
    rintro x hx hxu s ((hs | hs) | hs)
    · exact p.u1 x hx hxu s (Or.inl hs)
    · exact hBC x hx s (Or.inl hs)
    · exact p.u1 x hx hxu s (Or.inr hs)
  obtain ⟨x0, hx0, hx0BC⟩ := hBC
  obtain ⟨j, hj, rfl⟩ := exists_index hx0
  obtain ⟨i0, hi0, hBi0, hminI⟩ :=
    exists_min_idx P (fun x => ∃ s ∈ B ∪ C, G.Adj x s) ⟨j, hj, hx0BC⟩
  have hminI' : ∀ t, ∀ ht : t < P.length, t < i0 → ∀ s ∈ B ∪ C, ¬ G.Adj P[t] s :=
    fun t ht hti s hs h => hminI t ht hti ⟨s, hs, h⟩
  by_cases hR0 : ∃ x ∈ P.take (i0 + 1), ∃ y ∈ r, G.Adj x y
  · exact (claim1b p hk hAc hi0 hBi0 hminI' hR0).elim
  push Not at hR0
  obtain ⟨s, hs, hfs⟩ := hBi0
  have hsS : s ∈ A ∪ B ∪ C := by
    rcases hs with hs | hs
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
  obtain ⟨T₁, T₂, a₁, b₁, a₂, b₂, hst, hsT⟩ := sc_stepdata_of_mem c.hS hsS
  have hsa : s ≠ a₁ := by
    rintro rfl
    rcases hs with hs | hs
    · exact Set.disjoint_left.mp (sc_dAB c.hS) hst.r1.ha hs
    · exact Set.disjoint_left.mp (sc_dAC c.hS) hst.r1.ha hs
  obtain ⟨hi1, hb1, -⟩ := subA p hAc hi0 hminI' hR0 hst hsT hsa hfs
  have hBc : ∀ b ∈ B, G.Adj P[i0] b := by
    by_contra hn
    push Not at hn
    obtain ⟨b', hb', hnb'⟩ := hn
    obtain ⟨T₁', T₂', a₁', b₁', a₂', b₂', hst', h1, h2⟩ :=
      sc_split_B c.hS (G.Adj P[i0]) hst.r1.hb hb' hb1 hnb'
    exact h2 (subA p hAc hi0 hminI' hR0 hst' hst'.r1.mem_b (hst'.r1.ne c.hS).symm h1).2.2
  have hfi1 : P[i0] ≠ f1 := by
    rw [← e0]; intro h; have := idx_inj p.ip.2.1 hi0 hpos h; omega
  refine Or.inr (Or.inl ⟨P.take (i0 + 1), BanData.isBanister ⟨ip_take p.ip (by omega),
    fun x hx => (p.out x (List.mem_of_mem_take hx)).1, head_take (by omega) p.hd,
    last_take hi0, ⟨(p.out f1 hf1P).1, hAc, ?_⟩, ⟨(p.out _ (List.getElem_mem hi0)).1, hBc,
    p.u1 _ (List.getElem_mem hi0) hfi1⟩, ?_⟩, fun x hx => List.mem_of_mem_take hx, hR0⟩)
  · rw [← e0]; exact hminI' 0 hpos (by omega)
  · intro x hx hx1 hxi s hs
    obtain ⟨t, ht, hti, rfl⟩ := mem_take_idx.mp hx
    have hti' : t < i0 := by
      rcases Nat.lt_or_ge t i0 with h | h
      · exact h
      · exact absurd (by congr 1; omega) hxi
    rcases hs with (hs | hs) | hs
    · exact p.u1 _ (List.getElem_mem ht) hx1 s (Or.inl hs)
    · exact hminI' t ht hti' s (Or.inl hs)
    · exact p.u1 _ (List.getElem_mem ht) hx1 s (Or.inr hs)
end claim1
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem fin3_pair : ∀ i j : Fin 3, i ≠ j → i ≠ 2 → j ≠ 2 → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  decide
theorem fin3_pair0 : ∀ i j : Fin 3, i ≠ j → i ≠ 0 → j ≠ 0 → (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  decide
theorem fin3_rest : ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l →
    (l = 0 ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))) ∨ (l = 1 ∧ ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0))) ∨
      (l = 2 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))) := by
  decide
theorem fin3_ne_cases : ∀ i j : Fin 3, i ≠ j →
    i = 2 ∨ j = 2 ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  decide
theorem fin3_ne_cases' : ∀ i j : Fin 3, i ≠ j → (i = 1 ∨ i = 2) ∨ (j = 1 ∨ j = 2) := by
  decide
theorem exists_head {l : List V} (h : l ≠ []) : ∃ x, l.head? = some x := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact ⟨a, rfl⟩
theorem exists_last {l : List V} (h : l ≠ []) : ∃ x, l.getLast? = some x :=
  ⟨l.getLast h, List.getLast?_eq_getLast h⟩
section main
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
  {P : List V} {f1 fk : V}
theorem main_step (p : PS G A C B r a₀ b₀ P f1 fk)
    {T₁ T₂ : List V} {a₁ b₁ a₂ b₂ : V} (hst : StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂) {x : V}
    (hx : x ∈ T₁) (hxb : x ≠ b₁) (hfx : G.Adj f1 x) (hna : ¬ G.Adj f1 a₂) :
    O122 G A C B r a₀ b₀ {x | x ∈ P} := by
  have c := p.c
  have hf1P : f1 ∈ P := mem_of_head p.hd
  have a0S : a₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_a
  have b0S : b₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_b
  have hrS : ∀ y ∈ r, y ∉ A ∪ B ∪ C := c.hr.out
  have hS1 : ∀ y ∈ T₁, y ∈ A ∪ B ∪ C := fun y hy => hst.r1.mem_S c.hS hy
  have hS2 : ∀ y ∈ T₂, y ∈ A ∪ B ∪ C := fun y hy => hst.r2.mem_S c.hS hy
  have hna2 : ∀ v ∈ P, ¬ G.Adj v a₂ := by
    intro v hv
    by_cases hv1 : v = f1
    · rw [hv1]; exact hna
    · exact p.u1 v hv hv1 a₂ (Or.inl hst.r2.ha)
  have hR := c.prism hst
  have hha := mkPrism_hd r T₁ T₂ a₀ a₁ a₂ c.hr.hd hst.r1.hd hst.r2.hd
  have hhb := mkPrism_tl r T₁ T₂ b₀ b₁ b₂ c.hr.tl hst.r1.tl hst.r2.tl
  by_cases hmaj : ∃ v ∈ P, SPGT.S10.IsMajor G ![a₀, a₁, a₂] ![b₀, b₁, b₂] v
  · obtain ⟨v, hv, ⟨i, j, hij, hi, hj⟩, ⟨i', j', hij', hi', hj'⟩⟩ := hmaj
    have hv2 := hna2 v hv
    have hva : G.Adj v a₀ ∧ G.Adj v a₁ := by
      rcases fin3_ne_cases i j hij with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hi hv2
      · exact absurd hj hv2
      · exact ⟨hi, hj⟩
      · exact ⟨hj, hi⟩
    have hvb : ∃ b ∈ B, G.Adj v b := by
      rcases fin3_ne_cases' i' j' hij' with (rfl | rfl) | (rfl | rfl)
      · exact ⟨b₁, hst.r1.hb, hi'⟩
      · exact ⟨b₂, hst.r2.hb, hi'⟩
      · exact ⟨b₁, hst.r1.hb, hj'⟩
      · exact ⟨b₂, hst.r2.hb, hj'⟩
    exact Or.inl ⟨v, hv, (p.out v hv).1, (p.out v hv).2, ⟨a₁, hst.r1.ha, hva.2⟩, hvb,
      ⟨a₀, c.hr.mem_a, hva.1⟩⟩
  push Not at hmaj
  obtain ⟨y, hy, hya, hfy⟩ := p.nk
  have hfkP : fk ∈ P := mem_of_last p.tl
  have hxatt : x ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {x | x ∈ P} :=
    ⟨⟨1, by simpa using hx⟩, f1, hf1P, hfx⟩
  have hyatt : y ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {x | x ∈ P} :=
    ⟨⟨0, by simpa using hy⟩, fk, hfkP, hfy⟩
  have hFK : ∀ v ∈ ({x | x ∈ P} : Set V), v ∉ SPGT.S10.pverts ![r, T₁, T₂] := by
    intro v hv ⟨i, hi⟩
    have hvP := p.out v hv
    fin_cases i
    · exact hvP.2 (by simpa using hi)
    · exact hvP.1 (hS1 v (by simpa using hi))
    · exact hvP.1 (hS2 v (by simpa using hi))
  have h101 := SPGT.S10.lemma_10_1 G c.hG ![r, T₁, T₂] ![a₀, a₁, a₂] ![b₀, b₁, b₂] hR hha hhb
    {x | x ∈ P} hFK (list_connected p.ip)
    (by
      rintro (⟨i, hi⟩ | hi | hi)
      · fin_cases i
        · have := hi hxatt
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Set.mem_setOf_eq] at this
          exact hrS x this (hS1 x hx)
        · have := hi hyatt
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
            Set.mem_setOf_eq] at this
          exact hrS y hy (hS1 y this)
        · have := hi hxatt
          simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Set.mem_setOf_eq] at this
          exact hst.disj x hx this
      · exact not_mem_range3 hya (fun (e : y = a₁) => hrS y hy (e ▸ hS1 a₁ hst.r1.mem_a))
          (fun (e : y = a₂) => hrS y hy (e ▸ hS2 a₂ hst.r2.mem_a)) (hi hyatt)
      · exact not_mem_range3 (fun (e : x = b₀) => b0S (e ▸ hS1 x hx)) hxb
          (fun (e : x = b₂) => hst.disj x hx (e ▸ hst.r2.mem_b)) (hi hxatt))
    hmaj
  obtain ⟨f, hf, hfP, hout⟩ := h101
  have hfP' : ∀ v ∈ f, v ∈ P := hfP
  have hfout : ∀ v ∈ f, v ∉ A ∪ B ∪ C ∧ v ∉ r := fun v hv => p.out v (hfP' v hv)
  have hfK : ∀ v ∈ f, v ∉ SPGT.S10.pverts ![r, T₁, T₂] := fun v hv => hFK v (hfP' v hv)
  have hmaj' : ∀ v ∈ f, ¬ SPGT.S10.IsMajor G ![a₀, a₁, a₂] ![b₀, b₁, b₂] v :=
    fun v hv => hmaj v (hfP' v hv)
  obtain ⟨h, hh⟩ := exists_head hf.1
  obtain ⟨l, hl⟩ := exists_last hf.1
  have hhf : h ∈ f := mem_of_head hh
  have hlf : l ∈ f := mem_of_last hl
  have pv0 : ∀ k ∈ r, k ∈ SPGT.S10.pverts ![r, T₁, T₂] := fun k hk => ⟨0, hk⟩
  have pv1 : ∀ k ∈ T₁, k ∈ SPGT.S10.pverts ![r, T₁, T₂] := fun k hk => ⟨1, hk⟩
  have pv2 : ∀ k ∈ T₂, k ∈ SPGT.S10.pverts ![r, T₁, T₂] := fun k hk => ⟨2, hk⟩
  have hdr1 : ∀ k ∈ r, k ∉ T₁ := fun k hk hk' => hrS k hk (hS1 k hk')
  have hdr2 : ∀ k ∈ r, k ∉ T₂ := fun k hk hk' => hrS k hk (hS2 k hk')
  rcases hout with h1 | h2 | h3 | h4
  · 
    exfalso
    obtain ⟨i, j, t, s, hO⟩ := h1
    rcases SPGT.S10.lemma_10_2 G c.hG _ _ _ hR hha hhb f hf hfK hmaj' i j t s hO with
      ⟨hli, hlj⟩ | hnd
    swap
    · exact c.hnd hnd
    obtain ⟨hij, ht, hs, hiff⟩ := hO
    have hlen := c.hlen
    have hi0 : i ≠ 0 := by
      rintro rfl; have : r.length = 2 := hli; omega
    have hj0 : j ≠ 0 := by
      rintro rfl; have : r.length = 2 := hlj; omega
    rcases fin3_pair0 i j hij hi0 hj0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hl2 : T₂.length = 2 := hlj
      have hs' : s + 1 < T₂.length := hs
      have hs0 : s = 0 := by omega
      subst hs0
      have : G.Adj l a₂ := (hiff l hlf a₂ (pv2 a₂ hst.r2.mem_a)).mpr
        (Or.inr ⟨hl, Or.inl (by
          show T₂[0]? = some a₂
          rw [← List.head?_eq_getElem?]; exact hst.r2.hd)⟩)
      exact hna2 l (hfP' l hlf) this
    · have hl2 : T₂.length = 2 := hli
      have ht' : t + 1 < T₂.length := ht
      have ht0 : t = 0 := by omega
      subst ht0
      have : G.Adj h a₂ := (hiff h hhf a₂ (pv2 a₂ hst.r2.mem_a)).mpr
        (Or.inl ⟨hh, Or.inl (by
          show T₂[0]? = some a₂
          rw [← List.head?_eq_getElem?]; exact hst.r2.hd)⟩)
      exact hna2 h (hfP' h hhf) this
  · 
    exfalso
    obtain ⟨-, hiff⟩ := h2
    exact hna2 h (hfP' h hhf)
      ((hiff h hhf a₂ (pv2 a₂ hst.r2.mem_a)).mpr (Or.inl ⟨hh, ⟨2, rfl⟩⟩))
  · 
    exfalso
    obtain ⟨hlen2, i, j, hij, hiff⟩ := h3
    have hi2 : i ≠ 2 := by
      rintro rfl
      exact hna2 h (hfP' h hhf)
        ((hiff h hhf a₂ (pv2 a₂ hst.r2.mem_a)).mpr (Or.inl ⟨hh, Or.inl rfl⟩))
    have hj2 : j ≠ 2 := by
      rintro rfl
      exact hna2 h (hfP' h hhf)
        ((hiff h hhf a₂ (pv2 a₂ hst.r2.mem_a)).mpr (Or.inl ⟨hh, Or.inr rfl⟩))
    have hab : ∀ k, ((k = ![a₀, a₁, a₂] i ∨ k = ![a₀, a₁, a₂] j) ↔ (k = a₀ ∨ k = a₁)) ∧
        ((k = ![b₀, b₁, b₂] i ∨ k = ![b₀, b₁, b₂] j) ↔ (k = b₀ ∨ k = b₁)) := by
      intro k
      rcases fin3_pair i j hij hi2 hj2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Iff.rfl, Iff.rfl⟩
      · exact ⟨or_comm, or_comm⟩
    have hne := head_ne_last_of_len hf.2.1 hlen2 hh hl
    refine ext_AB c hst.r1 hf hfout hh hl hne ?_ ?_
    · intro v hv k hk
      rw [hiff v hv k (pv0 k hk), (hab k).1, (hab k).2, hh, hl]
      have n1 : k ≠ a₁ := fun e => hrS k hk (e ▸ hS1 a₁ hst.r1.mem_a)
      have n2 : k ≠ b₁ := fun e => hrS k hk (e ▸ hS1 b₁ hst.r1.mem_b)
      simp only [Option.some_inj, n1, n2, or_false, eq_comm (a := h), eq_comm (a := l)]
    · intro v hv k hk
      rw [hiff v hv k (pv1 k hk), (hab k).1, (hab k).2, hh, hl]
      have n1 : k ≠ a₀ := fun e => a0S (e ▸ hS1 k hk)
      have n2 : k ≠ b₀ := fun e => b0S (e ▸ hS1 k hk)
      simp only [Option.some_inj, n1, n2, false_or, eq_comm (a := h), eq_comm (a := l)]
  · 
    obtain ⟨l4, h4 | h4⟩ := h4
    · exfalso
      obtain ⟨i, j, hij, hil, hjl, hhead, hlast, hedge⟩ := h4
      have hi2 : i ≠ 2 := by
        rintro rfl; exact hna2 h (hfP' h hhf) (hhead h hh).1
      have hj2 : j ≠ 2 := by
        rintro rfl; exact hna2 h (hfP' h hhf) (hhead h hh).2
      have hl4 : l4 = 2 := by
        rcases fin3_rest i j l4 hij hil hjl with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨e, -⟩
        · rcases h' with ⟨-, e⟩ | ⟨e, -⟩
          · exact absurd e hj2
          · exact absurd e hi2
        · rcases h' with ⟨-, e⟩ | ⟨e, -⟩
          · exact absurd e hj2
          · exact absurd e hi2
        · exact e
      subst hl4
      have hab : (∀ k, (k = ![a₀, a₁, a₂] i ∨ k = ![a₀, a₁, a₂] j) → (k = a₀ ∨ k = a₁)) ∧
          (G.Adj h a₀ ∧ G.Adj h a₁) := by
        rcases fin3_pair i j hij hi2 hj2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun k hk => hk, hhead h hh⟩
        · exact ⟨fun k hk => hk.symm, (hhead h hh).symm⟩
      refine ext_A c hst hf hfout hh hab.2.1 hab.2.2 ?_ ?_ ?_ ?_
      · intro v hv k hk hvk
        have hk2 : k ≠ a₂ := fun e => hdr2 k hk (e ▸ hst.r2.mem_a)
        rcases hedge v hv k (pv0 k hk) hk2 hvk with ⟨e1, e2⟩ | ⟨-, e2⟩
        · rw [hh] at e1
          refine ⟨(Option.some_inj.mp e1).symm, ?_⟩
          rcases hab.1 k e2 with e | e
          · exact e
          · exact absurd (e ▸ hst.r1.mem_a) (hdr1 k hk)
        · exact absurd e2 (hdr2 k hk)
      · intro v hv k hk hvk
        have hk2 : k ≠ a₂ := fun e => hst.disj k hk (e ▸ hst.r2.mem_a)
        rcases hedge v hv k (pv1 k hk) hk2 hvk with ⟨e1, e2⟩ | ⟨-, e2⟩
        · rw [hh] at e1
          refine ⟨(Option.some_inj.mp e1).symm, ?_⟩
          rcases hab.1 k e2 with e | e
          · exact absurd (e ▸ hS1 k hk) a0S
          · exact e
        · exact absurd e2 (hst.disj k hk)
      · intro v hv k hk hk2 hvk
        rcases hedge v hv k (pv2 k hk) hk2 hvk with ⟨-, e2⟩ | ⟨e1, -⟩
        · rcases hab.1 k e2 with e | e
          · exact absurd (e ▸ hS2 k hk) a0S
          · exact absurd (e ▸ hst.r1.mem_a) (fun h' => hst.disj k h' hk)
        · exact e1
      · obtain ⟨v, k, h1, h2, h3, h4⟩ := hlast
        exact ⟨v, k, h1, h2, h3, h4⟩
    · obtain ⟨i, j, hij, hil, hjl, hhead, hlast, hedge⟩ := h4
      have pr0 : ∀ k ∈ r, k ∈ SPGT.S10.pverts (SPGT.S10.revP ![r, T₁, T₂]) :=
        fun k hk => ⟨0, List.mem_reverse.mpr hk⟩
      have pr1 : ∀ k ∈ T₁, k ∈ SPGT.S10.pverts (SPGT.S10.revP ![r, T₁, T₂]) :=
        fun k hk => ⟨1, List.mem_reverse.mpr hk⟩
      have pr2 : ∀ k ∈ T₂, k ∈ SPGT.S10.pverts (SPGT.S10.revP ![r, T₁, T₂]) :=
        fun k hk => ⟨2, List.mem_reverse.mpr hk⟩
      have hb0S : ∀ k, k = b₀ → k ∉ A ∪ B ∪ C := fun k e => e ▸ b0S
      rcases fin3_rest i j l4 hij hil hjl with ⟨rfl, hij'⟩ | ⟨rfl, hij'⟩ | ⟨rfl, hij'⟩
      · 
        exfalso
        have hab : (∀ k, (k = ![b₀, b₁, b₂] i ∨ k = ![b₀, b₁, b₂] j) → (k = b₁ ∨ k = b₂)) ∧
            (G.Adj h b₁ ∧ G.Adj h b₂) := by
          rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun k hk => hk, hhead h hh⟩
          · exact ⟨fun k hk => hk.symm, (hhead h hh).symm⟩
        have hall : ∀ z ∈ P, z ∈ f := by
          by_contra hc
          push Not at hc
          apply p.min f hf hfP' hc
          right; rw [PA_rev]
          obtain ⟨v, k, h1, h2, h3, h4⟩ := hlast
          exact ⟨⟨h, hhf, b₁, Or.inl hst.r1.hb, hab.2.1⟩,
            ⟨v, mem_of_last h1, k, List.mem_reverse.mp h2, h3, h4⟩⟩
        rcases hedge f1 (hall f1 hf1P) x (pr1 x hx) (fun (e : x = b₀) => b0S (e ▸ hS1 x hx)) hfx with
          ⟨-, e2⟩ | ⟨-, e2⟩
        · rcases hab.1 x e2 with e | e
          · exact hxb e
          · exact hst.disj x hx (e ▸ hst.r2.mem_b)
        · exact hdr1 x (List.mem_reverse.mp e2) hx
      · 
        exfalso
        have hab : (∀ k, (k = ![b₀, b₁, b₂] i ∨ k = ![b₀, b₁, b₂] j) → (k = b₀ ∨ k = b₂)) ∧
            (G.Adj h b₀ ∧ G.Adj h b₂) := by
          rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun k hk => hk, hhead h hh⟩
          · exact ⟨fun k hk => hk.symm, (hhead h hh).symm⟩
        refine ext_A c.rev hst.symm.rev hf ?_ hh hab.2.1 hab.2.2 ?_ ?_ ?_ ?_
        · intro v hv
          rw [union_rev, List.mem_reverse]; exact hfout v hv
        · intro v hv k hk hvk
          rw [List.mem_reverse] at hk
          have hk1 : k ≠ b₁ := fun e => hdr1 k hk (e ▸ hst.r1.mem_b)
          rcases hedge v hv k (pr0 k hk) hk1 hvk with ⟨e1, e2⟩ | ⟨-, e2⟩
          · rw [hh] at e1
            refine ⟨(Option.some_inj.mp e1).symm, ?_⟩
            rcases hab.1 k e2 with e | e
            · exact e
            · exact absurd (e ▸ hst.r2.mem_b) (hdr2 k hk)
          · exact absurd (List.mem_reverse.mp e2) (hdr1 k hk)
        · intro v hv k hk hvk
          rw [List.mem_reverse] at hk
          have hk1 : k ≠ b₁ := fun e => hst.disj b₁ hst.r1.mem_b (e ▸ hk)
          rcases hedge v hv k (pr2 k hk) hk1 hvk with ⟨e1, e2⟩ | ⟨-, e2⟩
          · rw [hh] at e1
            refine ⟨(Option.some_inj.mp e1).symm, ?_⟩
            rcases hab.1 k e2 with e | e
            · exact absurd (hS2 k hk) (hb0S k e)
            · exact e
          · exact absurd hk (hst.disj k (List.mem_reverse.mp e2))
        · intro v hv k hk hk1 hvk
          rw [List.mem_reverse] at hk
          rcases hedge v hv k (pr1 k hk) hk1 hvk with ⟨-, e2⟩ | ⟨e1, -⟩
          · rcases hab.1 k e2 with e | e
            · exact absurd (hS1 k hk) (hb0S k e)
            · exact absurd (e ▸ hst.r2.mem_b) (hst.disj k hk)
          · exact e1
        · obtain ⟨v, k, h1, h2, h3, h4⟩ := hlast
          exact ⟨v, k, h1, h2, h3, h4⟩
      · 
        exfalso
        have hab : (∀ k, (k = ![b₀, b₁, b₂] i ∨ k = ![b₀, b₁, b₂] j) → (k = b₀ ∨ k = b₁)) ∧
            (G.Adj h b₀ ∧ G.Adj h b₁) := by
          rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun k hk => hk, hhead h hh⟩
          · exact ⟨fun k hk => hk.symm, (hhead h hh).symm⟩
        refine ext_A c.rev hst.rev hf ?_ hh hab.2.1 hab.2.2 ?_ ?_ ?_ ?_
        · intro v hv
          rw [union_rev, List.mem_reverse]; exact hfout v hv
        · intro v hv k hk hvk
          rw [List.mem_reverse] at hk
          have hk2 : k ≠ b₂ := fun e => hdr2 k hk (e ▸ hst.r2.mem_b)
          rcases hedge v hv k (pr0 k hk) hk2 hvk with ⟨e1, e2⟩ | ⟨-, e2⟩
          · rw [hh] at e1
            refine ⟨(Option.some_inj.mp e1).symm, ?_⟩
            rcases hab.1 k e2 with e | e
            · exact e
            · exact absurd (e ▸ hst.r1.mem_b) (hdr1 k hk)
          · exact absurd (List.mem_reverse.mp e2) (hdr2 k hk)
        · intro v hv k hk hvk
          rw [List.mem_reverse] at hk
          have hk2 : k ≠ b₂ := fun e => hst.disj k hk (e ▸ hst.r2.mem_b)
          rcases hedge v hv k (pr1 k hk) hk2 hvk with ⟨e1, e2⟩ | ⟨-, e2⟩
          · rw [hh] at e1
            refine ⟨(Option.some_inj.mp e1).symm, ?_⟩
            rcases hab.1 k e2 with e | e
            · exact absurd (hS1 k hk) (hb0S k e)
            · exact e
          · exact absurd (List.mem_reverse.mp e2) (hst.disj k hk)
        · intro v hv k hk hk2 hvk
          rw [List.mem_reverse] at hk
          rcases hedge v hv k (pr2 k hk) hk2 hvk with ⟨-, e2⟩ | ⟨e1, -⟩
          · rcases hab.1 k e2 with e | e
            · exact absurd (hS2 k hk) (hb0S k e)
            · exact absurd hk (hst.disj k (e ▸ hst.r1.mem_b))
          · exact e1
        · obtain ⟨v, k, h1, h2, h3, h4⟩ := hlast
          exact ⟨v, k, h1, h2, h3, h4⟩
theorem main_122 (p : PS G A C B r a₀ b₀ P f1 fk) (hAc : ¬ ∀ a ∈ A, G.Adj f1 a) :
    O122 G A C B r a₀ b₀ {x | x ∈ P} := by
  have c := p.c
  obtain ⟨s, hs, hfs⟩ := p.n1
  have hsS : s ∈ A ∪ B ∪ C := by
    rcases hs with hs | hs
    · exact Or.inl (Or.inl hs)
    · exact Or.inr hs
  obtain ⟨T₁, T₂, a₁, b₁, a₂, b₂, hst, hsT⟩ := sc_stepdata_of_mem c.hS hsS
  have hsb : s ≠ b₁ := by
    rintro rfl
    rcases hs with hs | hs
    · exact Set.disjoint_left.mp (sc_dAB c.hS) hs hst.r1.hb
    · exact Set.disjoint_left.mp (sc_dBC c.hS) hst.r1.hb hs
  by_cases ha2 : G.Adj f1 a₂
  · push Not at hAc
    obtain ⟨a', ha', hna'⟩ := hAc
    obtain ⟨T₁', T₂', a₁', b₁', a₂', b₂', hst', h1, h2⟩ :=
      sc_split_A c.hS (G.Adj f1) hst.r2.ha ha' ha2 hna'
    exact main_step p hst' hst'.r1.mem_a (hst'.r1.ne c.hS) h1 h2
  · exact main_step p hst hsT hsb hfs ha2
end main
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
section assemble
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
theorem core122 {P : List V} {f1 fk : V} (p : PS G A C B r a₀ b₀ P f1 fk) :
    O122 G A C B r a₀ b₀ {x | x ∈ P} := by
  have c := p.c
  by_cases hk : 2 ≤ P.length
  · by_cases hAc : ∀ a ∈ A, G.Adj f1 a
    · exact claim1_122 p hk hAc
    · exact main_122 p hAc
  have hpos : 0 < P.length := List.length_pos_iff.mpr p.ip.1
  have e0 := head_eq_getElem p.hd hpos
  have hmemP : ∀ x ∈ P, x = f1 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := exists_index hx
    have : t = 0 := by omega
    subst this; exact e0
  have hf1P : f1 ∈ P := mem_of_head p.hd
  have efk : fk = f1 := hmemP fk (mem_of_last p.tl)
  have hf1S := p.out f1 hf1P
  rcases W_all c hf1S.1 hf1S.2 with ⟨hmi, -⟩ | ⟨hM, -⟩ | ⟨hL, -⟩ | ⟨hR, hxr⟩
  · exfalso
    obtain ⟨-, -, hloc⟩ := hmi
    obtain ⟨s, hs, hfs⟩ := p.n1
    obtain ⟨y, hy, hya, hfy⟩ := p.nk
    rw [efk] at hfy
    have hsS : s ∈ A ∪ B ∪ C := by
      rcases hs with hs | hs
      · exact Or.inl (Or.inl hs)
      · exact Or.inr hs
    have hsX : s ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj f1 x} := ⟨Or.inl hsS, hfs⟩
    have hyX : y ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj f1 x} := ⟨Or.inr hy, hfy⟩
    rcases hloc with h | h | h | h
    · exact c.hr.out y hy (h hyX)
    · exact c.hr.out s (h hsX) hsS
    · rcases h hyX with h | h
      · exact c.hr.out y hy (Or.inl (Or.inl h))
      · exact hya h
    · rcases h hsX with h | h
      · rcases hs with hs | hs
        · exact Set.disjoint_left.mp (sc_dAB c.hS) hs h
        · exact Set.disjoint_left.mp (sc_dBC c.hS) h hs
      · exact c.hr.out b₀ c.hr.mem_b (h ▸ hsS)
  · exact Or.inl ⟨f1, hf1P, hM⟩
  · exact Or.inr (Or.inr (Or.inl ⟨P, f1, fk, p.ip, p.hd, p.tl, fun x hx => hx, hL, p.nk,
      fun x hx hxu => absurd (hmemP x hx) hxu⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨P, f1, fk, p.ip, p.hd, p.tl, fun x hx => hx, hR, ?_,
      fun x hx hxu => absurd (hmemP x hx) hxu⟩))
    rw [efk]; exact hxr
theorem core_F (c : Ctx G A C B r a₀ b₀) (F : Set V) (hF : ∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ f ∉ r)
    (hconn : StrongPerfectGraph.Main.IsConnectedSet G F) (hPA : PA G A C r a₀ F)
    (hmin : ∀ Y : Set V, Y ⊆ F → (∃ x ∈ F, x ∉ Y) → StrongPerfectGraph.Main.IsConnectedSet G Y →
      ¬ (PA G A C r a₀ Y ∨ PA G B C r.reverse b₀ Y)) :
    O122 G A C B r a₀ b₀ F := by
  obtain ⟨⟨u, hu, s, hs, hus⟩, ⟨w, hw, y, hy, hya, hwy⟩⟩ := hPA
  obtain ⟨P, hP, hPh, hPl, hPF⟩ := path_in_set hconn hu hw
  have hFP : ∀ x ∈ F, x ∈ P := by
    by_contra hc
    push Not at hc
    exact hmin {x | x ∈ P} hPF hc (list_connected hP)
      (Or.inl ⟨⟨u, mem_of_head hPh, s, hs, hus⟩, ⟨w, mem_of_last hPl, y, hy, hya, hwy⟩⟩)
  have hFeq : {x | x ∈ P} = F := Set.ext fun x => ⟨hPF x, hFP x⟩
  have hminL : ∀ l : List V, IsInducedPath G l → (∀ x ∈ l, x ∈ P) → (∃ x ∈ P, x ∉ l) →
      ¬ (PA G A C r a₀ {x | x ∈ l} ∨ PA G B C r.reverse b₀ {x | x ∈ l}) := by
    rintro l hl hlP ⟨x, hx, hxl⟩
    exact hmin {x | x ∈ l} (fun z hz => hPF z (hlP z hz)) ⟨x, hPF x hx, hxl⟩ (list_connected hl)
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  have e0 := head_eq_getElem hPh hpos
  have ek := last_eq_getElem hPl hpos
  have u1 : ∀ x ∈ P, x ≠ u → ∀ s ∈ A ∪ C, ¬ G.Adj x s := by
    intro x hx hxu s' hs' hxs
    obtain ⟨i, hi, rfl⟩ := exists_index hx
    have hi0 : i ≠ 0 := by rintro rfl; exact hxu e0
    refine hminL (P.drop i) (ip_drop hP hi) (fun z hz => List.mem_of_mem_drop hz)
      ⟨u, mem_of_head hPh, ?_⟩ (Or.inl ⟨⟨P[i], mem_drop_idx.mpr ⟨i, hi, le_refl _, rfl⟩, s', hs',
        hxs⟩, ⟨w, mem_of_last (last_drop hi hPl), y, hy, hya, hwy⟩⟩)
    intro hu'
    obtain ⟨t, ht, hit, he⟩ := mem_drop_idx.mp hu'
    rw [← e0] at he
    have := idx_inj hP.2.1 ht hpos he
    omega
  have u2 : ∀ x ∈ P, x ≠ w → ∀ y ∈ r, y ≠ a₀ → ¬ G.Adj x y := by
    intro x hx hxw y' hy' hya' hxy
    obtain ⟨i, hi, rfl⟩ := exists_index hx
    have hik : i ≠ P.length - 1 := by rintro rfl; exact hxw ek
    refine hminL (P.take (i + 1)) (ip_take hP (by omega)) (fun z hz => List.mem_of_mem_take hz)
      ⟨w, mem_of_last hPl, ?_⟩ (Or.inl ⟨⟨u, mem_of_head (head_take (by omega) hPh), s, hs, hus⟩,
        ⟨P[i], mem_take_idx.mpr ⟨i, hi, by omega, rfl⟩, y', hy', hya', hxy⟩⟩)
    intro hw'
    obtain ⟨t, ht, hit, he⟩ := mem_take_idx.mp hw'
    rw [← ek] at he
    have := idx_inj hP.2.1 ht (by omega) he
    omega
  have p : PS G A C B r a₀ b₀ P u w :=
    ⟨c, hP, hPh, hPl, fun x hx => hF x (hPF x hx), ⟨s, hs, hus⟩, ⟨y, hy, hya, hwy⟩, u1, u2, hminL⟩
  rw [← hFeq]
  exact core122 p
theorem main_ind : ∀ (n : ℕ) {A C B : Set V} {r : List V} {a₀ b₀ : V},
    Ctx G A C B r a₀ b₀ → ∀ F : Set V, F.ncard = n → (∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ f ∉ r) →
    StrongPerfectGraph.Main.IsConnectedSet G F →
    (PA G A C r a₀ F ∨ PA G B C r.reverse b₀ F) → O122 G A C B r a₀ b₀ F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A C B r a₀ b₀ c F hn hF hconn hPQ
  by_contra hno
  have hmin : ∀ Y : Set V, Y ⊆ F → (∃ x ∈ F, x ∉ Y) →
      StrongPerfectGraph.Main.IsConnectedSet G Y →
      ¬ (PA G A C r a₀ Y ∨ PA G B C r.reverse b₀ Y) := by
    rintro Y hYF ⟨x, hxF, hxY⟩ hYc hY
    apply hno
    refine O122_mono hYF (ih Y.ncard ?_ c Y rfl (fun f hf => hF f (hYF hf)) hYc hY)
    rw [← hn]
    exact Set.ncard_lt_ncard ⟨hYF, fun h => hxY (h hxF)⟩ (Set.toFinite F)
  rcases hPQ with hPA | hPB
  · exact hno (core_F c F hF hconn hPA hmin)
  · apply hno
    apply O122_rev
    refine core_F c.rev F ?_ hconn hPB ?_
    · intro f hf; rw [union_rev, List.mem_reverse]; exact hF f hf
    · intro Y hYF hne hYc hY
      rw [List.reverse_reverse] at hY
      exact hmin Y hYF hne hYc hY.symm
end assemble
theorem main_12_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (a₀ b₀ : V)
    (hK : IsMaximalStaircase G A C B r)
    (ha₀ : r.head? = some a₀) (hb₀ : r.getLast? = some b₀)
    (F : Set V) (hF : ∀ f ∈ F, f ∉ A ∪ B ∪ C ∧ f ∉ r)
    (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hloc : ¬ IsLocalStaircase A C B r a₀ b₀
      {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ ∃ f ∈ F, G.Adj f x}) :
    (∃ v ∈ F, IsMajor G A C B r v) ∨
    (∃ R : List V, IsBanister G A C B R ∧ (∀ x ∈ R, x ∈ F) ∧ ∀ x ∈ R, ∀ y ∈ r, ¬ G.Adj x y) ∨
    (∃ (R : List V) (u w : V), IsInducedPath G R ∧ R.head? = some u ∧ R.getLast? = some w ∧
      (∀ x ∈ R, x ∈ F) ∧ IsLeftStar G A C B u ∧ (∃ y ∈ r, y ≠ a₀ ∧ G.Adj w y) ∧
      ∀ x ∈ R, x ≠ u → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) ∨
    (∃ (R : List V) (u w : V), IsInducedPath G R ∧ R.head? = some u ∧ R.getLast? = some w ∧
      (∀ x ∈ R, x ∈ F) ∧ IsRightStar G A C B u ∧ (∃ y ∈ r, y ≠ b₀ ∧ G.Adj w y) ∧
      ∀ x ∈ R, x ≠ u → ∀ s ∈ A ∪ B ∪ C, ¬ G.Adj x s) := by
  have hr := ban_data hK.1.2.1 ha₀ hb₀
  have c : Ctx G A C B r a₀ b₀ := ⟨hG, hK4, hprism, h1, hK, hr⟩
  exact main_ind _ c F rfl hF hFconn (nonlocal_of c.hS hr hloc)
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
def H3 (G : SimpleGraph V) (A C B : Set V) (F : Set V) : Prop :=
  (∃ u ∈ F, IsLeftStar G A C B u) ∧ ∃ f ∈ F, ∃ s ∈ B ∪ C, G.Adj f s
def O3 (G : SimpleGraph V) (A C B : Set V) (r : List V) (F : Set V) : Prop :=
  (∃ v ∈ F, IsMajor G A C B r v) ∨ ∃ R : List V, IsBanister G A C B R ∧ ∀ x ∈ R, x ∈ F
section basics3
variable {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
theorem O3_mono {F F' : Set V} (h : F ⊆ F') (hO : O3 G A C B r F) : O3 G A C B r F' := by
  rcases hO with ⟨v, hv, h1⟩ | ⟨R, h1, h2⟩
  · exact Or.inl ⟨v, h hv, h1⟩
  · exact Or.inr ⟨R, h1, fun x hx => h (h2 x hx)⟩
theorem O3_rev {F : Set V} (hO : O3 G B C A r.reverse F) : O3 G A C B r F := by
  rcases hO with ⟨v, hv, h1⟩ | ⟨R, h1, h2⟩
  · exact Or.inl ⟨v, hv, major_rev.mp h1⟩
  · exact Or.inr ⟨R.reverse, isBanister_rev h1, fun x hx => h2 x (List.mem_reverse.mp hx)⟩
theorem ban_BC (hS : IsStepConnected G A C B) (hr : BanData G A C B r a₀ b₀) {x s : V}
    (hx : x ∈ r) (hs : s ∈ B ∪ C) (h : G.Adj x s) : x = b₀ := by
  have hsS : s ∈ A ∪ B ∪ C := by
    rcases hs with hs | hs
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
  rcases (ban_S_adj hr hx hsS).mp h.symm with ⟨rfl, hsA⟩ | ⟨rfl, -⟩
  · exfalso
    rcases hs with hs | hs
    · exact Set.disjoint_left.mp (sc_dAB hS) hsA hs
    · exact Set.disjoint_left.mp (sc_dAC hS) hsA hs
  · rfl
end basics3
structure PS3 (G : SimpleGraph V) (A C B : Set V) (r : List V) (a₀ b₀ : V) (P : List V)
    (f1 fk : V) : Prop where
  c : Ctx G A C B r a₀ b₀
  ip : IsInducedPath G P
  hd : P.head? = some f1
  tl : P.getLast? = some fk
  out : ∀ x ∈ P, x ∉ A ∪ B ∪ C
  ls : IsLeftStar G A C B f1
  nk : ∃ s ∈ B ∪ C, G.Adj fk s
  u1 : ∀ x ∈ P, IsLeftStar G A C B x → x = f1
  u2 : ∀ x ∈ P, x ≠ fk → ∀ s ∈ B ∪ C, ¬ G.Adj x s
  min : ∀ l : List V, IsInducedPath G l → (∀ x ∈ l, x ∈ P) → (∃ x ∈ P, x ∉ l) →
    ¬ (H3 G A C B {x | x ∈ l} ∨ H3 G B C A {x | x ∈ l})
  nomaj : ∀ v ∈ P, ¬ IsMajor G A C B r v
  noban : ∀ R : List V, IsBanister G A C B R → ¬ ∀ x ∈ R, x ∈ P
section ps3
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
  {a₀ b₀ : V} {P : List V} {f1 fk : V}
theorem PS3.f1P (p : PS3 G A C B r a₀ b₀ P f1 fk) : f1 ∈ P := mem_of_head p.hd
theorem PS3.fkP (p : PS3 G A C B r a₀ b₀ P f1 fk) : fk ∈ P := mem_of_last p.tl
theorem PS3.ne (p : PS3 G A C B r a₀ b₀ P f1 fk) : f1 ≠ fk := by
  rintro rfl
  obtain ⟨s, hs, h⟩ := p.nk
  exact p.ls.2.2 s hs h
theorem PS3.len (p : PS3 G A C B r a₀ b₀ P f1 fk) : 2 ≤ P.length := len_two_of_ne p.hd p.tl p.ne
theorem PS3.pos (p : PS3 G A C B r a₀ b₀ P f1 fk) : 0 < P.length := by have := p.len; omega
theorem PS3.e0 (p : PS3 G A C B r a₀ b₀ P f1 fk) : P[0]'p.pos = f1 := head_eq_getElem p.hd p.pos
theorem PS3.ek (p : PS3 G A C B r a₀ b₀ P f1 fk) :
    P[P.length - 1]'(by have := p.pos; omega) = fk := last_eq_getElem p.tl p.pos
theorem PS3.no_rs (p : PS3 G A C B r a₀ b₀ P f1 fk) : ∀ x ∈ P, ¬ IsRightStar G A C B x := by
  intro x hx hR
  have c := p.c
  obtain ⟨b, hb⟩ := sc_Bne c.hS
  have hxk : x = fk := by
    by_contra hne; exact p.u2 x hx hne b (Or.inl hb) (hR.2.1 b hb)
  subst hxk
  have hmt : ∀ z, z ∈ P.tail ↔ z ∈ P ∧ z ≠ f1 := fun z => mem_tail_iff p.ip.2.1 p.hd
  have hAC : ∀ z ∈ P, z ≠ f1 → ∀ s ∈ A ∪ C, ¬ G.Adj z s := by
    intro z hz hz1 s hs hzs
    obtain ⟨j, hj, rfl⟩ := exists_index hz
    have hj0 : j ≠ 0 := by rintro rfl; exact hz1 p.e0
    apply p.min (P.drop j) (ip_drop p.ip hj) (fun w hw => List.mem_of_mem_drop hw)
      ⟨f1, p.f1P, ?_⟩
    · right
      exact ⟨⟨x, mem_of_last (last_drop hj p.tl), leftStar_rev.mpr hR⟩,
        ⟨P[j], mem_drop_idx.mpr ⟨j, hj, le_refl _, rfl⟩, s, by
          rcases hs with hs | hs
          · exact Or.inl hs
          · exact Or.inr hs, hzs⟩⟩
    · intro h1
      obtain ⟨t, ht, hjt, he⟩ := mem_drop_idx.mp h1
      rw [← p.e0] at he
      have := idx_inj p.ip.2.1 ht p.pos he
      omega
  refine p.noban P ⟨p.ip, p.out, f1, x, p.hd, p.tl, p.ls, hR, ?_⟩ (fun z hz => hz)
  rintro z hz h1 h2 s ((hs | hs) | hs)
  · exact hAC z hz h1 s (Or.inl hs)
  · exact p.u2 z hz h2 s (Or.inl hs)
  · exact hAC z hz h1 s (Or.inr hs)
theorem PS3.fk_r (p : PS3 G A C B r a₀ b₀ P f1 fk) : fk ∉ r := by
  intro h
  obtain ⟨s, hs, hfs⟩ := p.nk
  have := ban_BC p.c.hS p.c.hr h hs hfs
  subst this
  exact p.no_rs _ p.fkP p.c.hr.rs
theorem PS3.fk_notBc (p : PS3 G A C B r a₀ b₀ P f1 fk) : ¬ ∀ b ∈ B, G.Adj fk b := by
  intro hB
  rcases W_all p.c (p.out fk p.fkP) p.fk_r with ⟨-, -, h⟩ | ⟨hM, -⟩ | ⟨hL, -⟩ | ⟨hR, -⟩
  · rcases h with h | h
    · exact p.no_rs fk p.fkP h
    · exact h hB
  · exact p.nomaj fk p.fkP hM
  · exact p.ne (p.u1 fk p.fkP hL).symm
  · exact p.no_rs fk p.fkP hR
theorem PS3.no122 (p : PS3 G A C B r a₀ b₀ P f1 fk) {Y : Set V} (hYP : ∀ y ∈ Y, y ∈ P)
    (hY1 : f1 ∉ Y) (hYr : ∀ y ∈ Y, y ∉ r)
    (hYc : StrongPerfectGraph.Main.IsConnectedSet G Y)
    (hnl : PA G A C r a₀ Y ∨ PA G B C r.reverse b₀ Y) : False := by
  rcases main_ind _ p.c Y rfl (fun y hy => ⟨p.out y (hYP y hy), hYr y hy⟩) hYc hnl with
    ⟨v, hv, hM⟩ | ⟨R, hR, hRY, -⟩ | ⟨R, u, w, -, hu, -, hRY, hL, -⟩ |
    ⟨R, u, w, -, hu, -, hRY, hR', -⟩
  · exact p.nomaj v (hYP v hv) hM
  · exact p.noban R hR (fun x hx => hYP x (hRY x hx))
  · have huY := hRY u (mem_of_head hu)
    have := p.u1 u (hYP u huY) hL
    subst this
    exact hY1 huY
  · exact p.no_rs u (hYP u (hRY u (mem_of_head hu))) hR'
theorem PS3.L2 (p : PS3 G A C B r a₀ b₀ P f1 fk) :
    (∀ x ∈ P, x ∉ r) ∧ (∀ x ∈ P, x ≠ f1 → ∀ y ∈ r, y ≠ b₀ → ¬ G.Adj x y) := by
  have c := p.c
  have hb0 : b₀ ∉ P := fun h => p.no_rs b₀ h c.hr.rs
  have hk := p.len
  have key : ∀ x ∈ P, x ≠ f1 → ¬ ((x ∈ r ∧ x ≠ b₀) ∨ ∃ y ∈ r, y ≠ b₀ ∧ G.Adj x y) := by
    intro x0 hx0 hx01 hbad
    obtain ⟨j, hj, rfl⟩ := exists_index hx0
    obtain ⟨i, hi, ⟨hi1, hbi⟩, hmax⟩ := exists_max_idx P
      (fun x => x ≠ f1 ∧ ((x ∈ r ∧ x ≠ b₀) ∨ ∃ y ∈ r, y ≠ b₀ ∧ G.Adj x y)) ⟨j, hj, hx01, hbad⟩
    have hi0 : i ≠ 0 := by rintro rfl; exact hi1 p.e0
    have hlater : ∀ t, ∀ ht : t < P.length, i < t → P[t] ∉ r := by
      intro t ht hit hr
      have ht1 : P[t] ≠ f1 := by
        rw [← p.e0]; intro h; have := idx_inj p.ip.2.1 ht p.pos h; omega
      have hnb : P[t] ≠ b₀ := fun e => hb0 (e ▸ List.getElem_mem ht)
      exact hmax t ht hit ⟨ht1, Or.inl ⟨hr, hnb⟩⟩
    have hir : P[i] ∉ r := by
      intro hr
      have hnb : P[i] ≠ b₀ := fun e => hb0 (e ▸ List.getElem_mem hi)
      by_cases hik : i = P.length - 1
      · subst hik; rw [p.ek] at hr; exact p.fk_r hr
      · have hi' : i + 1 < P.length := by omega
        have ht1 : P[i + 1] ≠ f1 := by
          rw [← p.e0]; intro h; have := idx_inj p.ip.2.1 hi' p.pos h; omega
        exact hmax (i + 1) hi' (by omega) ⟨ht1, Or.inr ⟨P[i], hr, hnb,
          (ip_adj_iff p.ip hi' hi).mpr (Or.inr rfl)⟩⟩
    have hy : ∃ y ∈ r, y ≠ b₀ ∧ G.Adj P[i] y := by
      rcases hbi with ⟨h, -⟩ | h
      · exact absurd h hir
      · exact h
    obtain ⟨y, hy, hyb, hiy⟩ := hy
    apply p.no122 (Y := {x | x ∈ P.drop i}) (fun z hz => List.mem_of_mem_drop hz)
    · intro h1
      obtain ⟨t, ht, hit, he⟩ := mem_drop_idx.mp h1
      rw [← p.e0] at he
      have := idx_inj p.ip.2.1 ht p.pos he
      omega
    · intro z hz
      obtain ⟨t, ht, hit, rfl⟩ := mem_drop_idx.mp hz
      rcases Nat.lt_or_ge i t with h | h
      · exact hlater t ht h
      · have : t = i := by omega
        subst this; exact hir
    · exact list_connected (ip_drop p.ip hi)
    · right; rw [PA_rev]
      obtain ⟨s, hs, hfs⟩ := p.nk
      exact ⟨⟨fk, mem_of_last (last_drop hi p.tl), s, hs, hfs⟩,
        ⟨P[i], mem_drop_idx.mpr ⟨i, hi, le_refl _, rfl⟩, y, hy, hyb, hiy⟩⟩
  refine ⟨?_, fun x hx hx1 y hy hyb hxy => key x hx hx1 (Or.inr ⟨y, hy, hyb, hxy⟩)⟩
  intro x hx hxr
  have hxb : x ≠ b₀ := fun e => hb0 (e ▸ hx)
  by_cases hx1 : x = f1
  · subst hx1
    have h1 : 1 < P.length := by omega
    have hne : P[1] ≠ x := by
      rw [← p.e0]; intro h; have := idx_inj p.ip.2.1 h1 p.pos h; omega
    exact key P[1] (List.getElem_mem h1) hne (Or.inr ⟨x, hxr, hxb, by
      rw [← p.e0]; exact (ip_adj_iff p.ip h1 p.pos).mpr (Or.inr rfl)⟩)
  · exact key x hx hx1 (Or.inl ⟨hxr, hxb⟩)
end ps3
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
section ps3b
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
  {a₀ b₀ : V} {P : List V} {f1 fk : V}
theorem PS3.L3_edges (p : PS3 G A C B r a₀ b₀ P f1 fk) {T₁ T₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (hst : StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂) {y : V} (hy : y ∈ T₁) (hya : y ≠ a₁)
    (hfy : G.Adj fk y) (hnb2 : ¬ G.Adj fk b₂) :
    ∀ x ∈ P, ∀ z ∈ T₂, G.Adj x z → x = f1 ∧ z = a₂ := by
  have c := p.c
  obtain ⟨hL2a, hL2b⟩ := p.L2
  have a0S : a₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_a
  have b0S : b₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_b
  have hS1 : ∀ w ∈ T₁, w ∈ A ∪ B ∪ C := fun w hw => hst.r1.mem_S c.hS hw
  have hS2 : ∀ w ∈ T₂, w ∈ A ∪ B ∪ C := fun w hw => hst.r2.mem_S c.hS hw
  have hfk2 : ∀ z ∈ T₂, ¬ G.Adj fk z := by
    intro z hz hfz
    have hall := c.single hst (p.out fk p.fkP) p.fk_r (i := 1) (j := 2) (by decide) (x := y) (y := z)
      (by simpa using hy) (by simpa using hz) hfy hfz
      (Or.inl (not_mem_range3 (fun (e : y = a₀) => a0S (e ▸ hS1 y hy)) hya
        (fun (e : y = a₂) => hst.disj y hy (e ▸ hst.r2.mem_a))))
      (Or.inr (not_mem_range3 (fun (e : z = b₀) => b0S (e ▸ hS2 z hz))
        (fun (e : z = b₁) => hst.disj b₁ hst.r1.mem_b (e ▸ hz))
        (fun (e : z = b₂) => hnb2 (e ▸ hfz))))
    obtain ⟨w, hw, hfw⟩ := hall 0
    simp only [Matrix.cons_val_zero] at hw
    rcases W_all c (p.out fk p.fkP) p.fk_r with ⟨⟨-, -, hloc⟩, -⟩ | ⟨hM, -⟩ | ⟨hL, -⟩ | ⟨hR, -⟩
    · have hyX : y ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj fk x} := ⟨Or.inl (hS1 y hy), hfy⟩
      have hzX : z ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj fk x} := ⟨Or.inl (hS2 z hz), hfz⟩
      have hwX : w ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj fk x} := ⟨Or.inr hw, hfw⟩
      rcases hloc with h | h | h | h
      · exact c.hr.out w hw (h hwX)
      · exact c.hr.out y (h hyX) (hS1 y hy)
      · rcases h hyX with h | h
        · exact hya ((hst.r1.memA_iff c.hS hy).mp h)
        · exact a0S (Set.mem_singleton_iff.mp h ▸ hS1 y hy)
      · rcases h hzX with h | h
        · exact hnb2 (((hst.r2.memB_iff c.hS hz).mp h) ▸ hfz)
        · exact b0S (Set.mem_singleton_iff.mp h ▸ hS2 z hz)
    · exact p.nomaj fk p.fkP hM
    · exact p.ne (p.u1 fk p.fkP hL).symm
    · exact p.no_rs fk p.fkP hR
  have hnotA2 : ∀ x ∈ P, ∀ z ∈ T₂, z ≠ a₂ → ¬ G.Adj x z := by
    intro x hx z hz hza hxz
    have hxk : x = fk := by
      by_contra hne; exact p.u2 x hx hne z (hst.r2.memBC c.hS hz hza) hxz
    subst hxk
    exact hfk2 z hz hxz
  intro x hx z hz hxz
  by_cases hza : z = a₂
  swap
  · exact absurd hxz (hnotA2 x hx z hz hza)
  subst hza
  refine ⟨?_, rfl⟩
  by_contra hx1
  obtain ⟨j, hj, rfl⟩ := exists_index hx
  obtain ⟨m, hm, hma, hmax⟩ := exists_max_idx P (fun x => G.Adj x z) ⟨j, hj, hxz⟩
  have hj0 : j ≠ 0 := by rintro rfl; exact hx1 p.e0
  have hjm : j ≤ m := by by_contra h; exact hmax j hj (by omega) hxz
  have hm0 : m ≠ 0 := by omega
  have hR := c.prism hst
  have hYP : ∀ w ∈ P.drop m, w ∈ P := fun w hw => List.mem_of_mem_drop hw
  have hY1 : f1 ∉ P.drop m := by
    intro h1
    obtain ⟨t, ht, hit, he⟩ := mem_drop_idx.mp h1
    rw [← p.e0] at he
    have := idx_inj p.ip.2.1 ht p.pos he
    omega
  have hfkY : fk ∈ P.drop m := mem_of_last (last_drop hm p.tl)
  have hzatt : z ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {w | w ∈ P.drop m} :=
    ⟨⟨2, by simpa using hz⟩, P[m], mem_drop_idx.mpr ⟨m, hm, le_refl _, rfl⟩, hma⟩
  have hyatt : y ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {w | w ∈ P.drop m} :=
    ⟨⟨1, by simpa using hy⟩, fk, hfkY, hfy⟩
  by_cases hl : ∀ w ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {w | w ∈ P.drop m},
      w ∉ ![r, T₁, T₂] 0
  · have h104 := SPGT.S10.lemma_10_4 G c.hG ![r, T₁, T₂] ![a₀, a₁, z] ![b₀, b₁, b₂] hR
      (mkPrism_hd r T₁ T₂ a₀ a₁ z c.hr.hd hst.r1.hd hst.r2.hd)
      (mkPrism_tl r T₁ T₂ b₀ b₁ b₂ c.hr.tl hst.r1.tl hst.r2.tl) c.hnd {w | w ∈ P.drop m}
      (by
        intro v hv ⟨i, hi⟩
        have hvP := hYP v hv
        fin_cases i
        · exact hL2a v hvP (by simpa using hi)
        · exact p.out v hvP (hS1 v (by simpa using hi))
        · exact p.out v hvP (hS2 v (by simpa using hi)))
      (list_connected (ip_drop p.ip hm))
      (fun h => absurd h (not_all_even hR c.hprism))
      (by
        rintro (⟨i, hi⟩ | hi | hi)
        · fin_cases i
          · have := hi hyatt
            simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Set.mem_setOf_eq] at this
            exact c.hr.out y this (hS1 y hy)
          · have := hi hzatt
            simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
              Set.mem_setOf_eq] at this
            exact hst.disj z this hst.r2.mem_a
          · have := hi hyatt
            simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Set.mem_setOf_eq] at this
            exact hst.disj y hy this
        · exact not_mem_range3 (fun (e : y = a₀) => a0S (e ▸ hS1 y hy)) hya
            (fun (e : y = z) => hst.disj y hy (e ▸ hst.r2.mem_a)) (hi hyatt)
        · exact not_mem_range3 (fun (e : z = b₀) => b0S (e ▸ hS2 z hst.r2.mem_a))
            (fun (e : z = b₁) => hst.disj b₁ hst.r1.mem_b (e ▸ hst.r2.mem_a)) (hst.r2.ne c.hS)
            (hi hzatt))
      0 hl
    have hb2 : b₂ ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {w | w ∈ P.drop m} := by
      rw [h104.2]; exact ⟨2, by decide, Or.inr rfl⟩
    obtain ⟨-, f, hf, hfb⟩ := hb2
    exact hnotA2 f (hYP f hf) b₂ hst.r2.mem_b (hst.r2.ne c.hS).symm hfb
  · push Not at hl
    obtain ⟨w, ⟨-, f, hf, hfw⟩, hw⟩ := hl
    simp only [Matrix.cons_val_zero] at hw
    have hf1 : f ≠ f1 := fun e => hY1 (e ▸ hf)
    have hwb : w = b₀ := by
      by_contra hne; exact hL2b f (hYP f hf) hf1 w hw hne hfw
    subst hwb
    apply p.no122 (Y := {w | w ∈ P.drop m}) hYP hY1 (fun v hv => hL2a v (hYP v hv))
      (list_connected (ip_drop p.ip hm))
    left
    exact ⟨⟨P[m], mem_drop_idx.mpr ⟨m, hm, le_refl _, rfl⟩, z, Or.inl hst.r2.ha, hma⟩,
      ⟨f, hf, w, hw, c.ne.symm, hfw⟩⟩
theorem PS3.L3 (p : PS3 G A C B r a₀ b₀ P f1 fk) :
    ∃ T₁ T₂ a₁ b₁ a₂ b₂, StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂ ∧
      (∃ y ∈ T₁, y ≠ a₁ ∧ G.Adj fk y) ∧ ¬ G.Adj fk b₂ := by
  have c := p.c
  obtain ⟨s, hs, hfs⟩ := p.nk
  have hsS : s ∈ A ∪ B ∪ C := by
    rcases hs with hs | hs
    · exact Or.inl (Or.inr hs)
    · exact Or.inr hs
  obtain ⟨T₁, T₂, a₁, b₁, a₂, b₂, hst, hsT⟩ := sc_stepdata_of_mem c.hS hsS
  have hsa : s ≠ a₁ := by
    rintro rfl
    rcases hs with hs | hs
    · exact Set.disjoint_left.mp (sc_dAB c.hS) hst.r1.ha hs
    · exact Set.disjoint_left.mp (sc_dAC c.hS) hst.r1.ha hs
  by_cases hb2 : G.Adj fk b₂
  · have hn := p.fk_notBc
    push Not at hn
    obtain ⟨b', hb', hnb'⟩ := hn
    obtain ⟨T₁', T₂', a₁', b₁', a₂', b₂', hst', h1, h2⟩ :=
      sc_split_B c.hS (G.Adj fk) hst.r2.hb hb' hb2 hnb'
    exact ⟨T₁', T₂', a₁', b₁', a₂', b₂', hst', ⟨b₁', hst'.r1.mem_b, (hst'.r1.ne c.hS).symm, h1⟩, h2⟩
  · exact ⟨T₁, T₂, a₁, b₁, a₂, b₂, hst, ⟨s, hsT, hsa, hfs⟩, hb2⟩
end ps3b
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
section ps3c
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
  {a₀ b₀ : V} {P : List V} {f1 fk : V}
theorem PS3.mem_drop1 (p : PS3 G A C B r a₀ b₀ P f1 fk) {x : V} :
    x ∈ P.drop 1 ↔ x ∈ P ∧ x ≠ f1 := by
  rw [List.drop_one]; exact mem_tail_iff p.ip.2.1 p.hd
theorem PS3.f1_notdrop (p : PS3 G A C B r a₀ b₀ P f1 fk) {j : ℕ} (hj0 : j ≠ 0) :
    f1 ∉ P.drop j := by
  intro h1
  obtain ⟨t, ht, hjt, he⟩ := mem_drop_idx.mp h1
  rw [← p.e0] at he
  have := idx_inj p.ip.2.1 ht p.pos he
  omega
theorem PS3.drop_PA (p : PS3 G A C B r a₀ b₀ P f1 fk) {j : ℕ} (hj : j < P.length) (hj0 : j ≠ 0)
    (hA : ∃ f ∈ P.drop j, ∃ s ∈ A ∪ C, G.Adj f s)
    (hR : ∃ f ∈ P.drop j, ∃ w ∈ r, w ≠ a₀ ∧ G.Adj f w) : False :=
  p.no122 (Y := {x | x ∈ P.drop j}) (fun _ h => List.mem_of_mem_drop h) (p.f1_notdrop hj0)
    (fun v hv => p.L2.1 v (List.mem_of_mem_drop hv)) (list_connected (ip_drop p.ip hj))
    (Or.inl ⟨hA, hR⟩)
theorem PS3.noR0 (p : PS3 G A C B r a₀ b₀ P f1 fk) {T₁ T₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (hst : StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂) {y : V} (hy : y ∈ T₁) (hya : y ≠ a₁)
    (hfy : G.Adj fk y) {L : List V} (hL : IsInducedPath G L) (hLP : ∀ x ∈ L, x ∈ P)
    (hfkL : fk ∈ L) {u : V} (huL : u ∈ L) (hua : G.Adj u a₂)
    (hr0 : ∀ x ∈ L, ∀ w ∈ r, ¬ G.Adj x w) (hb2 : ∀ x ∈ L, ¬ G.Adj x b₂) : False := by
  have c := p.c
  have a0S : a₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_a
  have b0S : b₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_b
  have hS1 : ∀ w ∈ T₁, w ∈ A ∪ B ∪ C := fun w hw => hst.r1.mem_S c.hS hw
  have hS2 : ∀ w ∈ T₂, w ∈ A ∪ B ∪ C := fun w hw => hst.r2.mem_S c.hS hw
  have hR := c.prism hst
  have hzatt : a₂ ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {w | w ∈ L} :=
    ⟨⟨2, by simpa using hst.r2.mem_a⟩, u, huL, hua⟩
  have hyatt : y ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {w | w ∈ L} :=
    ⟨⟨1, by simpa using hy⟩, fk, hfkL, hfy⟩
  have hl : ∀ w ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {w | w ∈ L},
      w ∉ ![r, T₁, T₂] 0 := by
    rintro w ⟨-, f, hf, hfw⟩ hw
    simp only [Matrix.cons_val_zero] at hw
    exact hr0 f hf w hw hfw
  have h104 := SPGT.S10.lemma_10_4 G c.hG ![r, T₁, T₂] ![a₀, a₁, a₂] ![b₀, b₁, b₂] hR
    (mkPrism_hd r T₁ T₂ a₀ a₁ a₂ c.hr.hd hst.r1.hd hst.r2.hd)
    (mkPrism_tl r T₁ T₂ b₀ b₁ b₂ c.hr.tl hst.r1.tl hst.r2.tl) c.hnd {w | w ∈ L}
    (by
      intro v hv ⟨i, hi⟩
      have hvP := hLP v hv
      fin_cases i
      · exact p.L2.1 v hvP (by simpa using hi)
      · exact p.out v hvP (hS1 v (by simpa using hi))
      · exact p.out v hvP (hS2 v (by simpa using hi)))
    (list_connected hL)
    (fun h => absurd h (not_all_even hR c.hprism))
    (by
      rintro (⟨i, hi⟩ | hi | hi)
      · fin_cases i
        · have := hi hyatt
          simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Set.mem_setOf_eq] at this
          exact c.hr.out y this (hS1 y hy)
        · have := hi hzatt
          simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
            Set.mem_setOf_eq] at this
          exact hst.disj a₂ this hst.r2.mem_a
        · have := hi hyatt
          simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, Set.mem_setOf_eq] at this
          exact hst.disj y hy this
      · exact not_mem_range3 (fun (e : y = a₀) => a0S (e ▸ hS1 y hy)) hya
          (fun (e : y = a₂) => hst.disj y hy (e ▸ hst.r2.mem_a)) (hi hyatt)
      · exact not_mem_range3 (fun (e : a₂ = b₀) => b0S (e ▸ hS2 a₂ hst.r2.mem_a))
          (fun (e : a₂ = b₁) => hst.disj b₁ hst.r1.mem_b (e ▸ hst.r2.mem_a)) (hst.r2.ne c.hS)
          (hi hzatt))
    0 hl
  have hb2a : b₂ ∈ SPGT.S10.attach G (SPGT.S10.pverts ![r, T₁, T₂]) {w | w ∈ L} := by
    rw [h104.2]; exact ⟨2, by decide, Or.inr rfl⟩
  obtain ⟨-, f, hf, hfb⟩ := hb2a
  exact hb2 f hf hfb
theorem PS3.L4a (p : PS3 G A C B r a₀ b₀ P f1 fk) {T₁ T₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (hst : StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂) {y : V} (hy : y ∈ T₁) (hya : y ≠ a₁)
    (hfy : G.Adj fk y) (E : ∀ x ∈ P, ∀ z ∈ T₂, G.Adj x z → x = f1 ∧ z = a₂)
    (hb0 : ∀ x ∈ P, ¬ G.Adj x b₀) : False := by
  have c := p.c
  obtain ⟨hL2a, hL2b⟩ := p.L2
  have hf1a2 : G.Adj f1 a₂ := p.ls.2.1 a₂ hst.r2.ha
  have hb2 : ∀ x ∈ P, ¬ G.Adj x b₂ := fun x hx h =>
    (hst.r2.ne c.hS) (E x hx b₂ hst.r2.mem_b h).2.symm
  have hpos := p.pos
  have hlen := p.len
  by_cases hw : ∃ w ∈ r, w ≠ a₀ ∧ G.Adj f1 w
  · obtain ⟨w, hw, hwa, hfw⟩ := hw
    obtain ⟨t, ht, rfl⟩ := exists_index hw
    have hr0 : 0 < r.length := List.length_pos_iff.mpr c.hr.ip.1
    have er0 := head_eq_getElem c.hr.hd hr0
    have ht0 : t ≠ 0 := by rintro rfl; exact hwa er0
    have hnotA0 : ∀ x ∈ r.drop t, x ≠ a₀ := by
      intro x hx e
      obtain ⟨s, hs, hts, rfl⟩ := mem_drop_idx.mp hx
      rw [← er0] at e
      have := idx_inj c.hr.ip.2.1 hs hr0 e
      omega
    have hT1p : 0 < T₁.length := List.length_pos_iff.mpr hst.r1.ip.1
    have eT1 := head_eq_getElem hst.r1.hd hT1p
    obtain ⟨j0, hj0, rfl⟩ := exists_index hy
    obtain ⟨m, hm, hma, hmax⟩ := exists_max_idx T₁ (G.Adj fk) ⟨j0, hj0, hfy⟩
    have hj0m : j0 ≤ m := by by_contra hc; exact hmax j0 hj0 (by omega) hfy
    have hj00 : j0 ≠ 0 := by rintro rfl; exact hya eT1
    have hnotA1 : ∀ x ∈ T₁.drop m, x ≠ a₁ := by
      intro x hx e
      obtain ⟨s, hs, hts, rfl⟩ := mem_drop_idx.mp hx
      rw [← eT1] at e
      have := idx_inj hst.r1.ip.2.1 hs hT1p e
      omega
    have hd1 : 1 < P.length := by omega
    have hfkd : fk ∈ P.drop 1 := mem_of_last (last_drop hd1 p.tl)
    have hQ1 : IsInducedPath G ((T₁.drop m).reverse ++ (P.drop 1).reverse) := by
      refine ip_append (ip_reverse (ip_drop hst.r1.ip hm)) (ip_reverse (ip_drop p.ip hd1)) ?_ ?_
      · intro x hx hx'
        rw [List.mem_reverse] at hx hx'
        exact p.out x (List.mem_of_mem_drop hx') (hst.r1.mem_S c.hS (List.mem_of_mem_drop hx))
      · intro x hx z hz
        rw [List.mem_reverse] at hx hz
        rw [List.getLast?_reverse, List.head?_reverse, head_drop hm, last_drop hd1 p.tl]
        simp only [Option.some.injEq]
        obtain ⟨s, hs, hms, rfl⟩ := mem_drop_idx.mp hx
        have hzP := List.mem_of_mem_drop hz
        constructor
        · intro h
          have hzk : z = fk := by
            by_contra hne
            exact p.u2 z hzP hne _ (hst.r1.memBC c.hS (List.getElem_mem hs)
              (hnotA1 _ (mem_drop_idx.mpr ⟨s, hs, hms, rfl⟩))) h.symm
          subst hzk
          have : s = m := by
            by_contra hne; exact hmax s hs (by omega) h.symm
          subst this
          exact ⟨rfl, rfl⟩
        · rintro ⟨e1, rfl⟩
          rw [← e1]; exact hma.symm
    have hcon := l24 G c.hG f1 (r.drop t).reverse ((T₁.drop m).reverse ++ (P.drop 1).reverse)
      T₂.reverse b₀ b₁ b₂ (ip_reverse (ip_drop c.hr.ip ht)) hQ1 (ip_reverse hst.r2.ip)
      (by rw [List.head?_reverse]; exact last_drop ht c.hr.tl)
      (by
        rw [List.head?_append, List.head?_reverse, last_drop hm hst.r1.tl]; rfl)
      (by rw [List.head?_reverse]; exact hst.r2.tl)
      (by
        intro x hx hx'
        rw [List.mem_reverse] at hx
        rw [List.mem_append, List.mem_reverse, List.mem_reverse] at hx'
        rcases hx' with hx' | hx'
        · exact ban_rung_disj c.hS c.hr hst.r1 x (List.mem_of_mem_drop hx)
            (List.mem_of_mem_drop hx')
        · exact hL2a x (List.mem_of_mem_drop hx') (List.mem_of_mem_drop hx))
      (by
        intro x hx hx'
        rw [List.mem_reverse] at hx hx'
        exact ban_rung_disj c.hS c.hr hst.r2 x (List.mem_of_mem_drop hx) hx')
      (by
        intro x hx hx'
        rw [List.mem_reverse] at hx'
        rw [List.mem_append, List.mem_reverse, List.mem_reverse] at hx
        rcases hx with hx | hx
        · exact hst.disj x (List.mem_of_mem_drop hx) hx'
        · exact p.out x (List.mem_of_mem_drop hx) (hst.r2.mem_S c.hS hx'))
      (by
        intro x hx z hz
        rw [List.mem_reverse] at hx
        have hxr := List.mem_of_mem_drop hx
        have hxa := hnotA0 x hx
        rw [List.mem_append, List.mem_reverse, List.mem_reverse] at hz
        rcases hz with hz | hz
        · rw [ban_rung_adj c.hS c.hr hst.r1 x hxr z (List.mem_of_mem_drop hz)]
          constructor
          · rintro (⟨h, -⟩ | h)
            · exact absurd h hxa
            · exact h
          · intro h; exact Or.inr h
        · have hzP := List.mem_of_mem_drop hz
          have hz1 := ((p.mem_drop1).mp hz).2
          constructor
          · intro h
            exfalso
            by_cases hxb : x = b₀
            · subst hxb; exact hb0 z hzP h.symm
            · exact hL2b z hzP hz1 x hxr hxb h.symm
          · rintro ⟨-, rfl⟩
            exact absurd (hst.r1.mem_S c.hS hst.r1.mem_b) (p.out _ hzP))
      (by
        intro x hx z hz
        rw [List.mem_reverse] at hx hz
        rw [ban_rung_adj c.hS c.hr hst.r2 x (List.mem_of_mem_drop hx) z hz]
        constructor
        · rintro (⟨h, -⟩ | h)
          · exact absurd h (hnotA0 x hx)
          · exact h
        · intro h; exact Or.inr h)
      (by
        intro x hx z hz
        rw [List.mem_reverse] at hz
        rw [List.mem_append, List.mem_reverse, List.mem_reverse] at hx
        rcases hx with hx | hx
        · rw [hst.adj x (List.mem_of_mem_drop hx) z hz]
          constructor
          · rintro (⟨h, -⟩ | h)
            · exact absurd h (hnotA1 x hx)
            · exact h
          · intro h; exact Or.inr h
        · have hxP := List.mem_of_mem_drop hx
          constructor
          · intro h
            exact absurd (E x hxP z hz h).1 ((p.mem_drop1).mp hx).2
          · rintro ⟨rfl, -⟩
            exact absurd (hst.r1.mem_S c.hS hst.r1.mem_b) (p.out _ hxP))
      ⟨r[t], by
        rw [List.mem_reverse]; exact mem_drop_idx.mpr ⟨t, ht, le_refl _, rfl⟩, hfw⟩
      ⟨P[1], by
        rw [List.mem_append, List.mem_reverse, List.mem_reverse]
        exact Or.inr (mem_drop_idx.mpr ⟨1, hd1, le_refl _, rfl⟩), by
        rw [← p.e0]; exact (ip_adj_iff p.ip hpos hd1).mpr (Or.inl rfl)⟩
      ⟨a₂, List.mem_reverse.mpr hst.r2.mem_a, hf1a2⟩
    have n0 : ¬ G.Adj f1 b₀ := hb0 f1 p.f1P
    have n1 : ¬ G.Adj f1 b₁ := p.ls.2.2 b₁ (Or.inl hst.r1.hb)
    have n2 : ¬ G.Adj f1 b₂ := p.ls.2.2 b₂ (Or.inl hst.r2.hb)
    tauto
  · push Not at hw
    have hr_only : ∀ x ∈ P, ∀ w ∈ r, G.Adj x w → x = f1 ∧ w = a₀ := by
      intro x hx w hw' hxw
      by_cases hx1 : x = f1
      · subst hx1
        by_contra hne
        exact hw w hw' (fun e => hne ⟨rfl, e⟩) hxw
      · have hwb : w ≠ b₀ := by rintro rfl; exact hb0 x hx hxw
        exact absurd hxw (hL2b x hx hx1 w hw' hwb)
    by_cases ha0 : G.Adj f1 a₀
    · refine ext_A c hst.symm p.ip (fun x hx => ⟨p.out x hx, hL2a x hx⟩) p.hd ha0 hf1a2 hr_only E
        ?_ ⟨fk, y, p.tl, hy, hya, hfy⟩
      intro x hx z hz hza hxz
      by_cases hxk : x = fk
      · subst hxk; exact p.tl
      · exact absurd hxz (p.u2 x hx hxk z (hst.r1.memBC c.hS hz hza))
    · refine p.noR0 hst hy hya hfy p.ip (fun x hx => hx) p.fkP p.f1P hf1a2 ?_ hb2
      intro x hx w hw' hxw
      obtain ⟨rfl, rfl⟩ := hr_only x hx w hw' hxw
      exact ha0 hxw
theorem PS3.L4b (p : PS3 G A C B r a₀ b₀ P f1 fk) {T₁ T₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (hst : StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂) {y : V} (hy : y ∈ T₁) (hya : y ≠ a₁)
    (hfy : G.Adj fk y) (E : ∀ x ∈ P, ∀ z ∈ T₂, G.Adj x z → x = f1 ∧ z = a₂)
    (hfkb0 : G.Adj fk b₀) (honly : ∀ x ∈ P, G.Adj x b₀ → x = fk) : False := by
  have c := p.c
  obtain ⟨hL2a, hL2b⟩ := p.L2
  have a0S : a₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_a
  have b0S : b₀ ∉ A ∪ B ∪ C := c.hr.out _ c.hr.mem_b
  have hS1 : ∀ w ∈ T₁, w ∈ A ∪ B ∪ C := fun w hw => hst.r1.mem_S c.hS hw
  have hS2 : ∀ w ∈ T₂, w ∈ A ∪ B ∪ C := fun w hw => hst.r2.mem_S c.hS hw
  have hlen := p.len
  have hd1 : 1 < P.length := by omega
  have hfkd : fk ∈ P.drop 1 := mem_of_last (last_drop hd1 p.tl)
  have hfkT1 : ∀ z ∈ T₁, G.Adj fk z → z = b₁ := by
    intro z hz hfz
    by_contra hzb
    have hall := c.single hst (p.out fk p.fkP) p.fk_r (i := 0) (j := 1) (by decide)
      (x := b₀) (y := z) (by simpa using c.hr.mem_b) (by simpa using hz) hfkb0 hfz
      (Or.inl (not_mem_range3 c.ne.symm (fun (e : b₀ = a₁) => b0S (e ▸ hS1 a₁ hst.r1.mem_a))
        (fun (e : b₀ = a₂) => b0S (e ▸ hS2 a₂ hst.r2.mem_a))))
      (Or.inr (not_mem_range3 (fun (e : z = b₀) => b0S (e ▸ hS1 z hz)) hzb
        (fun (e : z = b₂) => hst.disj z hz (e ▸ hst.r2.mem_b))))
    obtain ⟨w, hw, hfw⟩ := hall 2
    exact p.ne (E fk p.fkP w (by simpa using hw) hfw).1.symm
  by_cases ha1 : ∃ x ∈ P.drop 1, G.Adj x a₁
  · obtain ⟨x, hx, hxa⟩ := ha1
    exact p.drop_PA hd1 one_ne_zero ⟨x, hx, a₁, Or.inl hst.r1.ha, hxa⟩
      ⟨fk, hfkd, b₀, c.hr.mem_b, c.ne.symm, hfkb0⟩
  push Not at ha1
  have hyb : y = b₁ := hfkT1 y hy hfy
  subst hyb
  have hf1k := p.ne
  have hrf1 : ∀ T : List V, ∀ aT bT : V, RungData G A C B T aT bT → ∀ z ∈ T,
      (G.Adj f1 z ↔ z = aT) := by
    intro T aT bT hT z hz
    constructor
    · intro h
      by_contra hne
      exact p.ls.2.2 z (hT.memBC c.hS hz hne) h
    · rintro rfl; exact p.ls.2.1 _ hT.ha
  have hip2 : IsInducedPath G (b₀ :: T₂.reverse) := by
    refine ip_cons (ip_reverse hst.r2.ip)
      (fun h => c.hr.out b₀ c.hr.mem_b (hst.r2.mem_S c.hS (List.mem_reverse.mp h))) ?_
    intro x hx
    rw [List.mem_reverse] at hx
    rw [List.head?_reverse, hst.r2.tl, c.hr.b_adj (hst.r2.mem_S c.hS hx),
      hst.r2.memB_iff c.hS hx]
    exact ⟨fun h => by rw [h], fun h => (Option.some_inj.mp h).symm⟩
  have hT2p := hst.r2.len c.hS
  have hT1p := hst.r1.len c.hS
  have hb0a2 : b₀ ≠ a₂ := fun e => b0S (e ▸ hS2 a₂ hst.r2.mem_a)
  have hole1 := cycle_even c.hG p.ip hip2
    (by
      intro x hx hx'
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hL2a x hx c.hr.mem_b
      · exact p.out x hx (hS2 x (List.mem_reverse.mp hx')))
    p.hd p.tl rfl
    (by rw [List.getLast?_cons, List.getLast?_reverse, hst.r2.hd])
    (by
      intro x hx z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · constructor
        · intro h; exact Or.inl ⟨honly x hx h, rfl⟩
        · rintro (⟨rfl, -⟩ | ⟨-, h⟩)
          · exact hfkb0
          · exact absurd h hb0a2
      · rw [List.mem_reverse] at hz
        have hzb0 : z ≠ b₀ := fun e => b0S (e ▸ hS2 z hz)
        constructor
        · intro h; exact Or.inr (E x hx z hz h)
        · rintro (⟨-, h⟩ | ⟨rfl, hz2⟩)
          · exact absurd h hzb0
          · rw [hz2]; exact p.ls.2.1 a₂ hst.r2.ha)
    (by simp only [List.length_cons, List.length_reverse]; omega)
  have hole2 := cycle_even c.hG p.ip (ip_reverse hst.r1.ip)
    (fun x hx hx' => p.out x hx (hS1 x (List.mem_reverse.mp hx')))
    p.hd p.tl (by rw [List.head?_reverse]; exact hst.r1.tl)
    (by rw [List.getLast?_reverse]; exact hst.r1.hd)
    (by
      intro x hx z hz
      rw [List.mem_reverse] at hz
      by_cases hx1 : x = f1
      · subst hx1
        rw [hrf1 T₁ a₁ y hst.r1 z hz]
        constructor
        · intro h; exact Or.inr ⟨rfl, h⟩
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h hf1k
          · exact h
      have hxd : x ∈ P.drop 1 := (p.mem_drop1).mpr ⟨hx, hx1⟩
      constructor
      · intro h
        by_cases hza : z = a₁
        · subst hza; exact absurd h (ha1 x hxd)
        by_cases hxk : x = fk
        · subst hxk; exact Or.inl ⟨rfl, hfkT1 z hz h⟩
        · exact absurd h (p.u2 x hx hxk z (hst.r1.memBC c.hS hz hza))
      · rintro (⟨rfl, rfl⟩ | ⟨h, -⟩)
        · exact hfy
        · exact absurd h hx1)
    (by simp only [List.length_reverse]; omega)
  rw [List.length_reverse] at hole2
  simp only [List.length_cons, List.length_reverse] at hole1
  have e1 := even_of_odd_pred ((banister_rung_odd G c.hG c.hprism A C B c.hS r c.hban).1 T₁
    hst.r1.isRung) (by omega)
  have e2 := even_of_odd_pred ((banister_rung_odd G c.hG c.hprism A C B c.hS r c.hban).1 T₂
    hst.r2.isRung) (by omega)
  have h3 : Even P.length := (Nat.even_add.mp hole2).mpr e1
  have h4 : Even (P.length + T₂.length) := Nat.even_add.mpr (by tauto)
  rw [← add_assoc, Nat.even_add_one] at hole1
  exact hole1 h4
end ps3c
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
section ps3d
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
  {a₀ b₀ : V} {P : List V} {f1 fk : V}
theorem PS3.banR0 (p : PS3 G A C B r a₀ b₀ P f1 fk) {i : ℕ} (hi : i + 1 < P.length)
    (hib : G.Adj (P[i]'(by omega)) b₀)
    (hmin : ∀ t, ∀ ht : t < P.length, t < i → ¬ G.Adj P[t] b₀) :
    BanData G A C B (P.take (i + 1) ++ [b₀]) f1 b₀ := by
  have c := p.c
  have hb0P : b₀ ∉ P := fun h => p.L2.1 b₀ h c.hr.mem_b
  have hik : ∀ t, ∀ ht : t < P.length, t ≤ i → P[t] ≠ fk := by
    intro t ht hti e
    rw [← p.ek] at e
    have := idx_inj p.ip.2.1 ht (by have := p.pos; omega) e
    omega
  refine ⟨?_, ?_, ?_, ?_, p.ls, c.hr.rs, ?_⟩
  · refine ip_append_single (ip_take p.ip (Nat.succ_pos i))
      (fun h => hb0P (List.mem_of_mem_take h)) ?_
    intro x hx
    rw [last_take (by omega : i < P.length)]
    obtain ⟨t, ht, hti, rfl⟩ := mem_take_idx.mp hx
    constructor
    · intro h
      have : t = i := by
        by_contra hne; exact hmin t ht (by omega) h
      subst this; rfl
    · intro h
      have := Option.some_inj.mp h
      rw [← this]; exact hib
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact p.out x (List.mem_of_mem_take hx)
    · rw [List.mem_singleton.mp hx]; exact c.hr.out b₀ c.hr.mem_b
  · rw [List.head?_append, head_take (Nat.succ_pos i) p.hd]; rfl
  · simp
  · intro x hx hx1 hxb s hs hxs
    rcases List.mem_append.mp hx with hx | hx
    swap
    · exact hxb (List.mem_singleton.mp hx)
    obtain ⟨t, ht, hti, rfl⟩ := mem_take_idx.mp hx
    have ht0 : t ≠ 0 := by rintro rfl; exact hx1 p.e0
    have hAC : ∀ s ∈ A ∪ C, ¬ G.Adj P[t] s := by
      intro s hs h
      exact p.drop_PA ht ht0 ⟨P[t], mem_drop_idx.mpr ⟨t, ht, le_refl _, rfl⟩, s, hs, h⟩
        ⟨P[i], mem_drop_idx.mpr ⟨i, by omega, by omega, rfl⟩, b₀, c.hr.mem_b, c.ne.symm, hib⟩
    rcases hs with (hs | hs) | hs
    · exact hAC s (Or.inl hs) hxs
    · exact p.u2 _ (List.getElem_mem ht) (hik t ht (by omega)) s (Or.inl hs) hxs
    · exact hAC s (Or.inr hs) hxs
theorem PS3.L5 (p : PS3 G A C B r a₀ b₀ P f1 fk) {T₁ T₂ : List V} {a₁ b₁ a₂ b₂ : V}
    (hst : StepData G A C B T₁ T₂ a₁ b₁ a₂ b₂) {y : V} (hy : y ∈ T₁) (hya : y ≠ a₁)
    (hfy : G.Adj fk y) (E : ∀ x ∈ P, ∀ z ∈ T₂, G.Adj x z → x = f1 ∧ z = a₂)
    {i : ℕ} (hi : i + 1 < P.length) (hib : G.Adj (P[i]'(by omega)) b₀)
    (hmin : ∀ t, ∀ ht : t < P.length, t < i → ¬ G.Adj P[t] b₀) : False := by
  have c := p.c
  have hR0 := p.banR0 hi hib hmin
  have hR := prism_of_step c.hS hR0 hst
  have hb0P : b₀ ∉ P := fun h => p.L2.1 b₀ h c.hr.mem_b
  have hS1 : ∀ w ∈ T₁, w ∈ A ∪ B ∪ C := fun w hw => hst.r1.mem_S c.hS hw
  have hS2 : ∀ w ∈ T₂, w ∈ A ∪ B ∪ C := fun w hw => hst.r2.mem_S c.hS hw
  have hiP : i < P.length := by omega
  have hPi : P[i] ∈ P.take (i + 1) ++ [b₀] :=
    List.mem_append_left _ (mem_take_idx.mpr ⟨i, hiP, by omega, rfl⟩)
  have hPiatt : P[i] ∈ SPGT.S10.attach G (SPGT.S10.pverts ![P.take (i + 1) ++ [b₀], T₁, T₂])
      {x | x ∈ P.drop (i + 1)} :=
    ⟨⟨0, by simpa using hPi⟩, P[i + 1], mem_drop_idx.mpr ⟨i + 1, hi, le_refl _, rfl⟩,
      (ip_adj_iff p.ip hi hiP).mpr (Or.inr rfl)⟩
  have hyatt : y ∈ SPGT.S10.attach G (SPGT.S10.pverts ![P.take (i + 1) ++ [b₀], T₁, T₂])
      {x | x ∈ P.drop (i + 1)} :=
    ⟨⟨1, by simpa using hy⟩, fk, mem_of_last (last_drop hi p.tl), hfy⟩
  have hl2 : ∀ w ∈ SPGT.S10.attach G (SPGT.S10.pverts ![P.take (i + 1) ++ [b₀], T₁, T₂])
      {x | x ∈ P.drop (i + 1)}, w ∉ ![P.take (i + 1) ++ [b₀], T₁, T₂] 2 := by
    rintro w ⟨-, f, hf, hfw⟩ hw
    have hw' : w ∈ T₂ := by simpa using hw
    have := (E f (List.mem_of_mem_drop hf) w hw' hfw).1
    subst this
    exact p.f1_notdrop (by omega : i + 1 ≠ 0) hf
  have h104 := SPGT.S10.lemma_10_4 G c.hG ![P.take (i + 1) ++ [b₀], T₁, T₂] ![f1, a₁, a₂]
    ![b₀, b₁, b₂] hR
    (mkPrism_hd _ T₁ T₂ f1 a₁ a₂ hR0.hd hst.r1.hd hst.r2.hd)
    (mkPrism_tl _ T₁ T₂ b₀ b₁ b₂ hR0.tl hst.r1.tl hst.r2.tl) c.hnd {x | x ∈ P.drop (i + 1)}
    (by
      intro v hv ⟨k, hk⟩
      have hvP := List.mem_of_mem_drop hv
      fin_cases k
      · have hk' : v ∈ P.take (i + 1) ++ [b₀] := by simpa using hk
        rcases List.mem_append.mp hk' with h | h
        · obtain ⟨t, ht, hti, he⟩ := mem_take_idx.mp h
          obtain ⟨t', ht', hit', he'⟩ := mem_drop_idx.mp hv
          have := idx_inj p.ip.2.1 ht ht' (he.trans he'.symm)
          omega
        · exact hb0P (List.mem_singleton.mp h ▸ hvP)
      · exact p.out v hvP (hS1 v (by simpa using hk))
      · exact p.out v hvP (hS2 v (by simpa using hk)))
    (list_connected (ip_drop p.ip hi))
    (fun h => absurd h (not_all_even hR c.hprism))
    (by
      rintro (⟨k, hk⟩ | hk | hk)
      · fin_cases k
        · have := hk hyatt
          have h' : y ∈ P.take (i + 1) ++ [b₀] := by simpa using this
          rcases List.mem_append.mp h' with h | h
          · exact p.out y (List.mem_of_mem_take h) (hS1 y hy)
          · exact c.hr.out b₀ c.hr.mem_b (List.mem_singleton.mp h ▸ hS1 y hy)
        · have := hk hPiatt
          exact p.out _ (List.getElem_mem hiP) (hS1 _ (by simpa using this))
        · have := hk hPiatt
          exact p.out _ (List.getElem_mem hiP) (hS2 _ (by simpa using this))
      · exact not_mem_range3 (fun (e : y = f1) => p.out f1 p.f1P (e ▸ hS1 y hy)) hya
          (fun (e : y = a₂) => hst.disj y hy (e ▸ hst.r2.mem_a)) (hk hyatt)
      · refine not_mem_range3 ?_ ?_ ?_ (hk hPiatt)
        · intro e; apply hb0P; rw [← e]; exact List.getElem_mem hiP
        · intro e; apply p.out _ (List.getElem_mem hiP); rw [e]; exact hS1 b₁ hst.r1.mem_b
        · intro e; apply p.out _ (List.getElem_mem hiP); rw [e]; exact hS2 b₂ hst.r2.mem_b)
    2 hl2
  have ha1 : a₁ ∈ SPGT.S10.attach G (SPGT.S10.pverts ![P.take (i + 1) ++ [b₀], T₁, T₂])
      {x | x ∈ P.drop (i + 1)} := by
    rw [h104.2]; exact ⟨1, by decide, Or.inl rfl⟩
  have hb0 : b₀ ∈ SPGT.S10.attach G (SPGT.S10.pverts ![P.take (i + 1) ++ [b₀], T₁, T₂])
      {x | x ∈ P.drop (i + 1)} := by
    rw [h104.2]; exact ⟨0, by decide, Or.inr rfl⟩
  obtain ⟨-, f, hf, hfa⟩ := ha1
  obtain ⟨-, g, hg, hgb⟩ := hb0
  exact p.drop_PA hi (by omega) ⟨f, hf, a₁, Or.inl hst.r1.ha, hfa⟩
    ⟨g, hg, b₀, c.hr.mem_b, c.ne.symm, hgb⟩
theorem PS3.false (p : PS3 G A C B r a₀ b₀ P f1 fk) : False := by
  obtain ⟨T₁, T₂, a₁, b₁, a₂, b₂, hst, ⟨y, hy, hya, hfy⟩, hnb2⟩ := p.L3
  have E := p.L3_edges hst hy hya hfy hnb2
  have h4 : ∃ x ∈ P, x ≠ fk ∧ G.Adj x b₀ := by
    by_contra h
    push Not at h
    by_cases hk : G.Adj fk b₀
    · exact p.L4b hst hy hya hfy E hk (fun x hx hxb => by
        by_contra hne; exact h x hx hne hxb)
    · exact p.L4a hst hy hya hfy E (fun x hx hxb => by
        by_cases hne : x = fk
        · subst hne; exact hk hxb
        · exact h x hx hne hxb)
  obtain ⟨x, hx, hxk, hxb⟩ := h4
  obtain ⟨j, hj, rfl⟩ := exists_index hx
  obtain ⟨i, hi, hib, hmin⟩ := exists_min_idx P (fun x => G.Adj x b₀) ⟨j, hj, hxb⟩
  have hij : i ≤ j := by by_contra hc; exact hmin j hj (by omega) hxb
  have hjk : j ≠ P.length - 1 := by rintro rfl; exact hxk p.ek
  exact p.L5 hst hy hya hfy E (i := i) (by omega) hib hmin
end ps3d
section assemble3
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem core3 {A C B : Set V} {r : List V} {a₀ b₀ : V} (c : Ctx G A C B r a₀ b₀) (F : Set V)
    (hF : ∀ f ∈ F, f ∉ A ∪ B ∪ C) (hconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hH : H3 G A C B F)
    (hmin : ∀ Y : Set V, Y ⊆ F → (∃ x ∈ F, x ∉ Y) → StrongPerfectGraph.Main.IsConnectedSet G Y →
      ¬ (H3 G A C B Y ∨ H3 G B C A Y)) :
    O3 G A C B r F := by
  by_contra hno
  obtain ⟨⟨u, hu, hL⟩, ⟨w, hw, s, hs, hws⟩⟩ := hH
  obtain ⟨P, hP, hPh, hPl, hPF⟩ := path_in_set hconn hu hw
  have hminL : ∀ l : List V, IsInducedPath G l → (∀ x ∈ l, x ∈ P) → (∃ x ∈ P, x ∉ l) →
      ¬ (H3 G A C B {x | x ∈ l} ∨ H3 G B C A {x | x ∈ l}) := by
    rintro l hl hlP ⟨x, hx, hxl⟩
    exact hmin {x | x ∈ l} (fun z hz => hPF z (hlP z hz)) ⟨x, hPF x hx, hxl⟩ (list_connected hl)
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  have e0 := head_eq_getElem hPh hpos
  have ek := last_eq_getElem hPl hpos
  have u1 : ∀ x ∈ P, IsLeftStar G A C B x → x = u := by
    intro x hx hxL
    by_contra hxu
    obtain ⟨i, hi, rfl⟩ := exists_index hx
    have hi0 : i ≠ 0 := by rintro rfl; exact hxu e0
    refine hminL (P.drop i) (ip_drop hP hi) (fun z hz => List.mem_of_mem_drop hz)
      ⟨u, mem_of_head hPh, ?_⟩ (Or.inl ⟨⟨P[i], mem_drop_idx.mpr ⟨i, hi, le_refl _, rfl⟩, hxL⟩,
        ⟨w, mem_of_last (last_drop hi hPl), s, hs, hws⟩⟩)
    intro hu'
    obtain ⟨t, ht, hit, he⟩ := mem_drop_idx.mp hu'
    rw [← e0] at he
    have := idx_inj hP.2.1 ht hpos he
    omega
  have u2 : ∀ x ∈ P, x ≠ w → ∀ s ∈ B ∪ C, ¬ G.Adj x s := by
    intro x hx hxw s' hs' hxs
    obtain ⟨i, hi, rfl⟩ := exists_index hx
    have hik : i ≠ P.length - 1 := by rintro rfl; exact hxw ek
    refine hminL (P.take (i + 1)) (ip_take hP (by omega)) (fun z hz => List.mem_of_mem_take hz)
      ⟨w, mem_of_last hPl, ?_⟩ (Or.inl ⟨⟨u, mem_of_head (head_take (by omega) hPh), hL⟩,
        ⟨P[i], mem_take_idx.mpr ⟨i, hi, by omega, rfl⟩, s', hs', hxs⟩⟩)
    intro hw'
    obtain ⟨t, ht, hit, he⟩ := mem_take_idx.mp hw'
    rw [← ek] at he
    have := idx_inj hP.2.1 ht (by omega) he
    omega
  have p : PS3 G A C B r a₀ b₀ P u w :=
    ⟨c, hP, hPh, hPl, fun x hx => hF x (hPF x hx), hL, ⟨s, hs, hws⟩, u1, u2, hminL,
      fun v hv hM => hno (Or.inl ⟨v, hPF v hv, hM⟩),
      fun R hR hRP => hno (Or.inr ⟨R, hR, fun x hx => hPF x (hRP x hx)⟩)⟩
  exact p.false
theorem main_ind3 : ∀ (n : ℕ) {A C B : Set V} {r : List V} {a₀ b₀ : V},
    Ctx G A C B r a₀ b₀ → ∀ F : Set V, F.ncard = n → (∀ f ∈ F, f ∉ A ∪ B ∪ C) →
    StrongPerfectGraph.Main.IsConnectedSet G F →
    (H3 G A C B F ∨ H3 G B C A F) → O3 G A C B r F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A C B r a₀ b₀ c F hn hF hconn hH
  by_contra hno
  have hmin : ∀ Y : Set V, Y ⊆ F → (∃ x ∈ F, x ∉ Y) →
      StrongPerfectGraph.Main.IsConnectedSet G Y → ¬ (H3 G A C B Y ∨ H3 G B C A Y) := by
    rintro Y hYF ⟨x, hxF, hxY⟩ hYc hY
    apply hno
    refine O3_mono hYF (ih Y.ncard ?_ c Y rfl (fun f hf => hF f (hYF hf)) hYc hY)
    rw [← hn]
    exact Set.ncard_lt_ncard ⟨hYF, fun h => hxY (h hxF)⟩ (Set.toFinite F)
  rcases hH with hA | hB
  · exact hno (core3 c F hF hconn hA hmin)
  · apply hno
    apply O3_rev
    refine core3 c.rev F ?_ hconn hB ?_
    · intro f hf; rw [union_rev]; exact hF f hf
    · intro Y hYF hne hYc hY
      exact hmin Y hYF hne hYc hY.symm
end assemble3
theorem main_12_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (hK : IsMaximalStaircase G A C B r)
    (F : Set V) (hFS : F ⊆ (A ∪ B ∪ C)ᶜ) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFleft : ∃ u ∈ F, IsLeftStar G A C B u)
    (hFatt : ∃ s ∈ B ∪ C, ∃ f ∈ F, G.Adj s f) :
    (∃ v ∈ F, IsMajor G A C B r v) ∨
      ∃ R : List V, IsBanister G A C B R ∧ ∀ x ∈ R, x ∈ F := by
  obtain ⟨-, -, a₀, b₀, ha, hb, -⟩ := hK.1.2.1
  have hr := ban_data hK.1.2.1 ha hb
  have c : Ctx G A C B r a₀ b₀ := ⟨hG, hK4, hprism, h1, hK, hr⟩
  obtain ⟨s, hs, f, hf, hsf⟩ := hFatt
  exact main_ind3 _ c F rfl (fun f hf => hFS hf) hFconn
    (Or.inl ⟨hFleft, ⟨f, hf, s, hs, hsf.symm⟩⟩)
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
structure H5 (G : SimpleGraph V) (A C B : Set V) (r : List V) (a₀ b₀ : V) (qs : List V)
    (q₁ qₖ : V) : Prop where
  c : Ctx G A C B r a₀ b₀
  sm : IsStronglyMaximalStaircase G A C B r
  h2 : ¬ HasTwoBreaker G
  hq : IsInducedPath Gᶜ qs
  h1q : qs.head? = some q₁
  hkq : qs.getLast? = some qₖ
  ne : q₁ ≠ qₖ
  LD : ∀ x ∈ qs, x ≠ qₖ → IsLeftDiagonal G A C B r b₀ x
  RD : ∀ x ∈ qs, x ≠ q₁ → IsRightDiagonal G A C B r a₀ x
  nRD : ¬ IsRightDiagonal G A C B r a₀ q₁
  nLD : ¬ IsLeftDiagonal G A C B r b₀ qₖ
section h5
variable {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V} {qs : List V}
  {q₁ qₖ : V}
theorem ld_rev {x : V} : IsLeftDiagonal G B C A r.reverse a₀ x ↔ IsRightDiagonal G A C B r a₀ x := by
  unfold IsLeftDiagonal IsRightDiagonal; simp only [union_rev, List.mem_reverse]
theorem rd_rev {x : V} : IsRightDiagonal G B C A r.reverse b₀ x ↔ IsLeftDiagonal G A C B r b₀ x := by
  unfold IsLeftDiagonal IsRightDiagonal; simp only [union_rev, List.mem_reverse]
theorem sm_rev (h : IsStronglyMaximalStaircase G A C B r) :
    IsStronglyMaximalStaircase G B C A r.reverse := by
  refine ⟨max_rev h.1, ?_⟩
  rcases h.2 with h' | h'
  · exact Or.inl h'
  · right; rw [union_rev]; exact h'
theorem H5.rev (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) :
    H5 G B C A r.reverse b₀ a₀ qs.reverse qₖ q₁ := by
  refine ⟨h.c.rev, sm_rev h.sm, h.h2, ip_reverse h.hq, ?_, ?_, h.ne.symm, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_reverse]; exact h.hkq
  · rw [List.getLast?_reverse]; exact h.h1q
  · intro x hx hx1; rw [ld_rev]; exact h.RD x (List.mem_reverse.mp hx) hx1
  · intro x hx hx1; rw [rd_rev]; exact h.LD x (List.mem_reverse.mp hx) hx1
  · rw [rd_rev]; exact h.nLD
  · rw [ld_rev]; exact h.nRD
theorem H5.q1mem (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) : q₁ ∈ qs := mem_of_head h.h1q
theorem H5.qkmem (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) : qₖ ∈ qs := mem_of_last h.hkq
theorem H5.out (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) {x : V} (hx : x ∈ qs) :
    x ∉ A ∪ B ∪ C ∧ x ∉ r := by
  by_cases hxk : x = qₖ
  · subst hxk
    have := h.RD x hx (h.ne.symm)
    exact ⟨this.1, this.2.1⟩
  · have := h.LD x hx hxk
    exact ⟨this.1, this.2.1⟩
theorem H5.adj_b0 (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) {x : V} (hx : x ∈ qs) (hxk : x ≠ qₖ) :
    G.Adj x b₀ := (h.LD x hx hxk).2.2 b₀ (Or.inr rfl)
theorem H5.adj_a0 (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) {x : V} (hx : x ∈ qs) (hx1 : x ≠ q₁) :
    G.Adj x a₀ := (h.RD x hx hx1).2.2 a₀ (Or.inr rfl)
theorem H5.Acomp (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) {x : V} (hx : x ∈ qs) (hxk : x ≠ qₖ) :
    ∀ a ∈ A, G.Adj x a := fun a ha => (h.LD x hx hxk).2.2 a (Or.inl ha)
theorem H5.Bcomp (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) {x : V} (hx : x ∈ qs) (hx1 : x ≠ q₁) :
    ∀ b ∈ B, G.Adj x b := fun b hb => (h.RD x hx hx1).2.2 b (Or.inl hb)
theorem H5.q1_nB (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : G.Adj q₁ a₀) :
    ∃ b ∈ B, ¬ G.Adj q₁ b := by
  by_contra hc
  push Not at hc
  apply h.nRD
  obtain ⟨h1, h2⟩ := h.out h.q1mem
  refine ⟨h1, h2, ?_⟩
  rintro x (hx | hx)
  · exact hc x hx
  · rw [Set.mem_singleton_iff.mp hx]; exact ha
theorem H5.qk_nA (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (hb : G.Adj qₖ b₀) :
    ∃ a ∈ A, ¬ G.Adj qₖ a := by
  by_contra hc
  push Not at hc
  apply h.nLD
  obtain ⟨h1, h2⟩ := h.out h.qkmem
  refine ⟨h1, h2, ?_⟩
  rintro x (hx | hx)
  · exact hc x hx
  · rw [Set.mem_singleton_iff.mp hx]; exact hb
theorem H5.notLS (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) {x : V} (hx : x ∈ qs) (hx1 : x ≠ q₁) :
    ¬ IsLeftStar G A C B x := by
  intro hL
  obtain ⟨b, hb⟩ := sc_Bne h.c.hS
  exact hL.2.2 b (Or.inl hb) (h.Bcomp hx hx1 b hb)
theorem H5.notRS (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) {x : V} (hx : x ∈ qs) (hxk : x ≠ qₖ) :
    ¬ IsRightStar G A C B x := by
  intro hR
  obtain ⟨a, ha⟩ := sc_Ane h.c.hS
  exact hR.2.2 a (Or.inl ha) (h.Acomp hx hxk a ha)
theorem H5.hasS (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) {x : V} (hx : x ∈ qs) :
    ∃ s ∈ A ∪ B ∪ C, G.Adj x s := by
  by_cases hxk : x = qₖ
  · subst hxk
    obtain ⟨b, hb⟩ := sc_Bne h.c.hS
    exact ⟨b, Or.inl (Or.inr hb), h.Bcomp hx h.ne.symm b hb⟩
  · obtain ⟨a, ha⟩ := sc_Ane h.c.hS
    exact ⟨a, Or.inl (Or.inl ha), h.Acomp hx hxk a ha⟩
theorem berge_compl {G : SimpleGraph V} (hG : IsBerge G) : IsBerge Gᶜ :=
  ⟨hG.2, by rw [compl_compl]; exact hG.1⟩
theorem compl_adj_iff {G : SimpleGraph V} {x y : V} : Gᶜ.Adj x y ↔ x ≠ y ∧ ¬ G.Adj x y := by
  rw [SimpleGraph.compl_adj]
theorem H5.r_even [Fintype V] [DecidableEq V] (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) :
    Even r.length :=
  even_of_odd_pred h.c.hodd (by have := h.c.hlen; omega)
theorem Ctx.int_nbr [Fintype V] [DecidableEq V] (c : Ctx G A C B r a₀ b₀) {q : V} (hqr : q ∉ r)
    (ha : G.Adj q a₀) (hb : G.Adj q b₀) : ∃ x ∈ r, x ≠ a₀ ∧ x ≠ b₀ ∧ G.Adj q x := by
  by_contra hno
  push Not at hno
  have hre : Even r.length := even_of_odd_pred c.hodd (by have := c.hlen; omega)
  have := cycle_even c.hG c.hr.ip (ip_single G q)
    (by intro x hx hx'; simp only [List.mem_singleton] at hx'; subst hx'; exact hqr hx)
    c.hr.hd c.hr.tl rfl rfl
    (by
      intro x hx y hy
      simp only [List.mem_singleton] at hy; subst hy
      constructor
      · intro hxy
        by_cases hxa : x = a₀
        · exact Or.inr ⟨hxa, rfl⟩
        by_cases hxb : x = b₀
        · exact Or.inl ⟨hxb, rfl⟩
        exact absurd hxy.symm (hno x hx hxa hxb)
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
        · exact hb.symm
        · exact ha.symm)
    (by simp only [List.length_singleton]; have := c.hlen; omega)
  simp only [List.length_singleton] at this
  rw [Nat.even_add_one] at this
  exact this hre
theorem H5.case1 [Fintype V] [DecidableEq V] (h : H5 G A C B r a₀ b₀ qs q₁ qₖ)
    (ha : G.Adj q₁ a₀) (hb : G.Adj qₖ b₀) : IsLeftStar G A C B q₁ := by
  by_contra hL
  have c := h.c
  have hQa : ∀ x ∈ qs, G.Adj x a₀ := by
    intro x hx
    by_cases hx1 : x = q₁
    · subst hx1; exact ha
    · exact h.adj_a0 hx hx1
  have hQb : ∀ x ∈ qs, G.Adj x b₀ := by
    intro x hx
    by_cases hxk : x = qₖ
    · subst hxk; exact hb
    · exact h.adj_b0 hx hxk
  obtain ⟨a, haA, hna⟩ := h.qk_nA hb
  obtain ⟨b, hbB, hnb⟩ := h.q1_nB ha
  apply c.h1
  refine one_breaker_of c {x | x ∈ qs} (fun q hq => (h.out hq).1) (fun q hq => (h.out hq).2)
    (list_connected h.hq) ⟨a, haA, qₖ, h.qkmem, fun e => hna e.symm⟩
    ⟨b, hbB, q₁, h.q1mem, fun e => hnb e.symm⟩
    (fun q hq => c.int_nbr (h.out hq).2 (hQa q hq) (hQb q hq))
    (fun q hq => h.hasS hq) (fun q hq => (hQa q hq).symm) ?_
  intro q hq hLq
  by_cases hq1 : q = q₁
  · subst hq1; exact hL hLq
  · exact h.notLS hq hq1 hLq
end h5
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
section ext2
variable {G : SimpleGraph V} {A C B : Set V}
theorem ip_adj_get {l : List V} (h : IsInducedPath G l) {i : ℕ} {u w : V} (hu : l[i]? = some u)
    (hw : l[i + 1]? = some w) : G.Adj u w := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hu
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hw
  exact (ip_adj_iff h hi hi').mpr (Or.inl rfl)
theorem sc_ext2 (hS : IsStepConnected G A C B) {x y a1 b1 : V} (hxS : x ∉ A ∪ B ∪ C)
    (hyS : y ∉ A ∪ B ∪ C) (hxy : x ≠ y) (ha1 : a1 ∈ A) (hb1 : b1 ∈ B) (h1 : G.Adj x b1)
    (h2 : G.Adj a1 y) (h3 : G.Adj x a1) (h4 : G.Adj y b1) (h5 : ¬ G.Adj x y)
    (h6 : ¬ G.Adj a1 b1) : IsStepConnected G (A ∪ {x}) (C ∪ ∅) (B ∪ {y}) := by
  have dAB := sc_dAB hS; have dAC := sc_dAC hS; have dBC := sc_dBC hS
  have xa : x ≠ a1 := fun e => hxS (e ▸ Or.inl (Or.inl ha1))
  have xb : x ≠ b1 := fun e => hxS (e ▸ Or.inl (Or.inr hb1))
  have ya : y ≠ a1 := fun e => hyS (e ▸ Or.inl (Or.inl ha1))
  have yb : y ≠ b1 := fun e => hyS (e ▸ Or.inl (Or.inr hb1))
  have ab : a1 ≠ b1 := fun e => Set.disjoint_left.mp dAB ha1 (e ▸ hb1)
  have hst : IsStep G (A ∪ {x}) (C ∪ ∅) (B ∪ {y}) [x, b1] [a1, y] := by
    refine ⟨⟨ip_pair h1, x, b1, rfl, rfl, Or.inr rfl, Or.inl hb1, ?_⟩,
      ⟨ip_pair h2, a1, y, rfl, rfl, Or.inl ha1, Or.inr rfl, ?_⟩, ?_, ?_⟩
    · intro z hz hzx hzb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact absurd rfl hzx
      · exact absurd rfl hzb
    · intro z hz hzx hzb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact absurd rfl hzx
      · exact absurd rfl hzb
    · intro z hz hz'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
      rcases hz with rfl | rfl <;> rcases hz' with e | e
      · exact xa e
      · exact hxy e
      · exact ab e.symm
      · exact yb e.symm
    · intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq]
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
      · exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => h3⟩
      · constructor
        · intro e; exact absurd e h5
        · rintro (⟨-, e⟩ | ⟨e, -⟩)
          · first | exact absurd e xb | first | exact absurd e xb | exact absurd e.symm xb | exact absurd e ya | exact absurd e.symm ya | exact absurd e ya | exact absurd e.symm ya
          · first | exact absurd e xb | exact absurd e.symm xb | exact absurd e ya | exact absurd e.symm ya
      · constructor
        · intro e; exact absurd e.symm h6
        · rintro (⟨e, -⟩ | ⟨-, e⟩)
          · first | exact absurd e xb | exact absurd e.symm xb | exact absurd e ya | exact absurd e.symm ya
          · first | exact absurd e xb | exact absurd e.symm xb | exact absurd e ya | exact absurd e.symm ya
      · exact ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => h4.symm⟩
  refine sc_extend hS _ _ _ Set.subset_union_left Set.subset_union_left Set.subset_union_left
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Set.disjoint_left]
    rintro z (hz | hz) (hz' | hz')
    · exact Set.disjoint_left.mp dAB hz hz'
    · rw [Set.mem_singleton_iff.mp hz'] at hz; exact hyS (Or.inl (Or.inl hz))
    · rw [Set.mem_singleton_iff.mp hz] at hz'; exact hxS (Or.inl (Or.inr hz'))
    · exact hxy ((Set.mem_singleton_iff.mp hz).symm.trans (Set.mem_singleton_iff.mp hz'))
  · rw [Set.disjoint_left]
    rintro z (hz | hz) (hz' | hz')
    · exact Set.disjoint_left.mp dAC hz hz'
    · exact hz'
    · rw [Set.mem_singleton_iff.mp hz] at hz'; exact hxS (Or.inr hz')
    · exact hz'
  · rw [Set.disjoint_left]
    rintro z (hz | hz) (hz' | hz')
    · exact Set.disjoint_left.mp dBC hz hz'
    · exact hz'
    · rw [Set.mem_singleton_iff.mp hz] at hz'; exact hyS (Or.inr hz')
    · exact hz'
  · rintro z (hz | hz) hzS
    · exact hz
    · rw [Set.mem_singleton_iff.mp hz] at hzS; exact absurd hzS hxS
  · rintro z (hz | hz) hzS
    · exact hz
    · rw [Set.mem_singleton_iff.mp hz] at hzS; exact absurd hzS hyS
  · rintro z (hz | hz) -
    · exact hz
    · exact absurd hz (Set.notMem_empty z)
  · intro v hv hvS
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at hv
    rcases hv with ((hv | rfl) | (hv | rfl)) | hv
    · exact absurd (Or.inl (Or.inl hv)) hvS
    · exact ⟨_, _, hst, Or.inl (by simp)⟩
    · exact absurd (Or.inl (Or.inr hv)) hvS
    · exact ⟨_, _, hst, Or.inr (by simp)⟩
    · exact absurd (Or.inr hv) hvS
  · rintro z (hz | hz) hzA
    · exact absurd hz hzA
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨_, _, hst, rfl, a1, ha1, rfl⟩
  · rintro z (hz | hz) hzB
    · exact absurd hz hzB
    · rw [Set.mem_singleton_iff.mp hz]
      exact ⟨_, _, step_symm hst, by simp, b1, hb1, by simp⟩
end ext2
section case3
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
  {a₀ b₀ : V} {qs : List V} {q₁ qₖ : V}
theorem Ctx.a0b0 (c : Ctx G A C B r a₀ b₀) : ¬ G.Adj a₀ b₀ := by
  have hpos : 0 < r.length := List.length_pos_iff.mpr c.hr.ip.1
  have e0 := head_eq_getElem c.hr.hd hpos
  have el := last_eq_getElem c.hr.tl hpos
  have := c.hlen
  rw [← e0, ← el, ip_adj_iff c.hr.ip hpos (by omega)]
  omega
theorem H5.anti (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) {L : List V} (hL : IsInducedPath Gᶜ L)
    (hd : ∀ x ∈ qs, x ∉ L) {l1 lm : V} (e1 : L.head? = some l1) (em : L.getLast? = some lm)
    (hc : ∀ x ∈ qs, ∀ y ∈ L, (Gᶜ.Adj x y ↔ (x = qₖ ∧ y = l1) ∨ (x = q₁ ∧ y = lm)))
    (hlen : 4 ≤ qs.length + L.length) : Even (qs.length + L.length) :=
  cycle_even (berge_compl h.c.hG) h.hq hL hd h.h1q h.hkq e1 em hc hlen
theorem H5.len2 (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) : 2 ≤ qs.length :=
  len_two_of_ne h.h1q h.hkq h.ne
theorem H5.even3 (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : ¬ G.Adj q₁ a₀) (hb : ¬ G.Adj qₖ b₀) :
    Even qs.length := by
  have c := h.c
  have hL : IsInducedPath Gᶜ [b₀, a₀] :=
    ip_pair ((compl_adj_iff).mpr ⟨c.ne.symm, fun e => c.a0b0 e.symm⟩)
  have := h.anti hL
    (by
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl
      · exact (h.out hx).2 c.hr.mem_b
      · exact (h.out hx).2 c.hr.mem_a)
    rfl rfl
    (by
      intro x hx y hy
      have hxr := (h.out hx).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [compl_adj_iff]
      rcases hy with rfl | rfl
      · have hne : x ≠ y := fun e => hxr (e ▸ c.hr.mem_b)
        constructor
        · rintro ⟨-, hn⟩
          left; refine ⟨?_, rfl⟩
          by_contra hxk; exact hn (h.adj_b0 hx hxk)
        · rintro (⟨rfl, -⟩ | ⟨-, e⟩)
          · exact ⟨hne, hb⟩
          · exact absurd e.symm c.ne
      · have hne : x ≠ y := fun e => hxr (e ▸ c.hr.mem_a)
        constructor
        · rintro ⟨-, hn⟩
          right; refine ⟨?_, rfl⟩
          by_contra hx1; exact hn (h.adj_a0 hx hx1)
        · rintro (⟨-, e⟩ | ⟨rfl, -⟩)
          · exact absurd e c.ne
          · exact ⟨hne, ha⟩)
    (by simp only [List.length_cons, List.length_nil]; have := h.len2; omega)
  simp only [List.length_cons, List.length_nil] at this
  exact (Nat.even_add.mp this).mpr (by decide)
theorem H5.case3A (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : ¬ G.Adj q₁ a₀) (hb : ¬ G.Adj qₖ b₀)
    (hA1 : ∃ a ∈ A, G.Adj qₖ a) : False := by
  have c := h.c
  have hkeven := h.even3 ha hb
  have hlenr := c.hlen
  obtain ⟨a1, ha1A, hka1⟩ := hA1
  have ha1S : a1 ∈ A ∪ B ∪ C := Or.inl (Or.inl ha1A)
  obtain ⟨T₁, T₂, x1, y1, x2, y2, hst, ha1T⟩ := sc_stepdata_of_mem c.hS ha1S
  have ex1 : a1 = x1 := (hst.r1.memA_iff c.hS ha1T).mp ha1A
  subst ex1
  set b1 := y2 with hb1def
  have hb1B : b1 ∈ B := hst.r2.hb
  have hb1S : b1 ∈ A ∪ B ∪ C := Or.inl (Or.inr hb1B)
  have hab1 : ¬ G.Adj a1 b1 := by
    rw [hst.adj a1 ha1T b1 hst.r2.mem_b]
    rintro (⟨-, e⟩ | ⟨e, -⟩)
    · exact hst.r2.ne c.hS e.symm
    · exact hst.r1.ne c.hS e
  have hab_ne : a1 ≠ b1 := fun e => Set.disjoint_left.mp (sc_dAB c.hS) ha1A (e ▸ hb1B)
  have a1b0 : ¬ G.Adj a1 b₀ := fun e => c.hr.rs.2.2 a1 (Or.inl ha1A) e.symm
  have hQa1 : ∀ x ∈ qs, G.Adj x a1 := by
    intro x hx
    by_cases hxk : x = qₖ
    · subst hxk; exact hka1
    · exact h.Acomp hx hxk a1 ha1A
  have hq1b1 : G.Adj q₁ b1 := by
    by_contra hn
    have hL : IsInducedPath Gᶜ [b₀, a1, b1] := by
      refine ip_cons (ip_pair ((compl_adj_iff).mpr ⟨hab_ne, hab1⟩)) ?_ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => c.hr.out b₀ c.hr.mem_b (e ▸ ha1S),
          fun e => c.hr.out b₀ c.hr.mem_b (e ▸ hb1S)⟩
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rw [compl_adj_iff, List.head?_cons, Option.some.injEq]
        rcases hx with hx | hx <;> rw [hx]
        · refine ⟨fun _ => rfl, fun _ => ⟨fun e => c.hr.out _ c.hr.mem_b (e ▸ ha1S),
            fun e => a1b0 e.symm⟩⟩
        · constructor
          · rintro ⟨-, hn'⟩; exact absurd (c.hr.rs.2.1 b1 hb1B) hn'
          · intro e; exact absurd e hab_ne
    have := h.anti hL
      (by
        intro x hx hx'
        have ⟨hxS, hxr⟩ := h.out hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with e | e | e <;> rw [e] at hxS hxr
        · exact hxr c.hr.mem_b
        · exact hxS ha1S
        · exact hxS hb1S)
      rfl rfl
      (by
        intro x hx y hy
        have ⟨hxS, hxr⟩ := h.out hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [compl_adj_iff]
        have hb0a1 : b₀ ≠ a1 := fun e => c.hr.out _ c.hr.mem_b (e ▸ ha1S)
        have hb0b1 : b₀ ≠ b1 := fun e => c.hr.out _ c.hr.mem_b (e ▸ hb1S)
        rcases hy with hy | hy | hy <;> rw [hy]
        · have hne : x ≠ b₀ := fun e => hxr (e ▸ c.hr.mem_b)
          constructor
          · rintro ⟨-, hn'⟩
            left; refine ⟨?_, rfl⟩
            by_contra hxk; exact hn' (h.adj_b0 hx hxk)
          · rintro (⟨e, -⟩ | ⟨-, e⟩)
            · rw [e]; exact ⟨e ▸ hne, hb⟩
            · exact absurd e hb0b1
        · constructor
          · rintro ⟨-, hn'⟩; exact absurd (hQa1 x hx) hn'
          · rintro (⟨-, e⟩ | ⟨-, e⟩)
            · exact absurd e.symm hb0a1
            · exact absurd e hab_ne
        · have hne : x ≠ b1 := fun e => hxS (e ▸ hb1S)
          constructor
          · rintro ⟨-, hn'⟩
            right; refine ⟨?_, rfl⟩
            by_contra hx1; exact hn' (h.Bcomp hx hx1 _ hb1B)
          · rintro (⟨-, e⟩ | ⟨e, -⟩)
            · exact absurd e.symm hb0b1
            · rw [e]; exact ⟨e ▸ hne, hn⟩)
      (by simp only [List.length_cons, List.length_nil]; have := h.len2; omega)
    simp only [List.length_cons, List.length_nil] at this
    have h3 : ¬ Even 3 := by decide
    exact h3 ((Nat.even_add.mp this).mp hkeven)
  have hQb1 : ∀ x ∈ qs, G.Adj x b1 := by
    intro x hx
    by_cases hx1 : x = q₁
    · subst hx1; exact hq1b1
    · exact h.Bcomp hx hx1 b1 hb1B
  have hnoR : ∀ x ∈ r, ∃ q ∈ qs, ¬ G.Adj x q := by
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, hxq⟩ := hc
    apply h.h2
    refine ⟨A, C, B, r, {x | x ∈ qs}, h.sm, fun q hq => h.out hq, list_connected h.hq,
      ⟨a1, ha1A, fun q hq => (hQa1 q hq).symm⟩, ⟨b1, hb1B, fun q hq => (hQb1 q hq).symm⟩,
      ⟨a₀, b₀, c.hr.hd, c.hr.tl, ⟨q₁, h.q1mem, fun e => ha e.symm⟩,
        ⟨qₖ, h.qkmem, fun e => hb e.symm⟩⟩, ⟨x, hx, hxq⟩⟩
  have hPr : IsInducedPath G (r ++ [b1]) := by
    refine ip_append_single c.hr.ip (fun e => c.hr.out _ e hb1S) ?_
    intro x hx
    rw [c.hr.tl, G.adj_comm, ban_S_adj c.hr hx hb1S]
    constructor
    · rintro (⟨-, hA⟩ | ⟨rfl, -⟩)
      · exact absurd hb1B (Set.disjoint_left.mp (sc_dAB c.hS) hA)
      · rfl
    · intro e; exact Or.inr ⟨(Option.some_inj.mp e).symm, hb1B⟩
  have hP : IsInducedPath G (a1 :: (r ++ [b1])) := by
    refine ip_cons hPr ?_ ?_
    · rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun e => c.hr.out _ e ha1S, hab_ne⟩
    · intro x hx
      rw [List.head?_append, c.hr.hd]
      simp only [Option.some_or]
      rcases List.mem_append.mp hx with hx | hx
      · rw [ban_S_adj c.hr hx ha1S]
        constructor
        · rintro (⟨rfl, -⟩ | ⟨-, hB⟩)
          · rfl
          · exact absurd hB (Set.disjoint_left.mp (sc_dAB c.hS) ha1A)
        · intro e; exact Or.inl ⟨(Option.some_inj.mp e).symm, ha1A⟩
      · rw [List.mem_singleton.mp hx]
        constructor
        · intro e; exact absurd e hab1
        · intro e
          exact absurd ((Option.some_inj.mp e) ▸ c.hr.mem_a) (fun h' => c.hr.out _ h' hb1S)
  have hPlen : (a1 :: (r ++ [b1])).length = r.length + 2 := by simp
  have hre := h.r_even
  have h21 := SPGT.Tools.lemma_2_1 G c.hG {x | x ∈ qs} (list_connected h.hq)
    (a1 :: (r ++ [b1])) (ipM hP)
    (by
      intro v hv hvq
      have ⟨hvS, hvr⟩ := h.out hvq
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | hv | rfl
      · exact hvS ha1S
      · exact hvr hv
      · exact hvS hb1S)
    (by rw [hPlen]; obtain ⟨m, hm⟩ := hre; exact ⟨m, by omega⟩)
    a1 b1 rfl (by rw [← List.cons_append, List.getLast?_concat]) (fun q hq => (hQa1 q hq).symm) (fun q hq => (hQb1 q hq).symm)
  rcases h21 with ⟨i, u, w, hu, hw, hcu, hcw⟩ | ⟨-, a, ha', b, hb', hab, hA, hB⟩ | ⟨hl4, -⟩
  · 
    have huw := ip_adj_get hP hu hw
    have hmem : ∀ z, (a1 :: (r ++ [b1]))[i]? = some z ∨ (a1 :: (r ++ [b1]))[i + 1]? = some z →
        (∀ q ∈ {x | x ∈ qs}, G.Adj z q) → z = a1 ∨ z = b1 := by
      intro z hz hzc
      have hzP : z ∈ a1 :: (r ++ [b1]) := by
        rcases hz with hz | hz
        · exact List.mem_of_getElem? hz
        · exact List.mem_of_getElem? hz
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hzP
      rcases hzP with rfl | hzr | rfl
      · exact Or.inl rfl
      · obtain ⟨q, hq, hnq⟩ := hnoR z hzr
        exact absurd (hzc q hq) hnq
      · exact Or.inr rfl
    rcases hmem u (Or.inl hu) hcu with rfl | rfl <;> rcases hmem w (Or.inr hw) hcw with rfl | rfl
    · exact huw.ne rfl
    · exact hab1 huw
    · exact hab1 huw.symm
    · exact huw.ne rfl
  · 
    have hpos : 0 < r.length := by omega
    have hPb0 : (a1 :: (r ++ [b1]))[r.length]? = some b₀ := by
      rw [show r.length = (r.length - 1) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?, c.hr.tl]
    have hPa0 : (a1 :: (r ++ [b1]))[1]? = some a₀ := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, List.getElem?_cons_succ,
        List.getElem?_append_left hpos, ← List.head?_eq_getElem?, c.hr.hd]
    have hna : ¬ G.Adj a b₀ := by
      intro e
      have := (hA _ _ hPb0).mp e
      rw [hPlen] at this
      omega
    have hnb : ¬ G.Adj b a₀ := by
      intro e
      have := (hB _ _ hPa0).mp e
      rw [hPlen] at this
      omega
    have eak : a = qₖ := by by_contra hne; exact hna (h.adj_b0 ha' hne)
    have eb1 : b = q₁ := by by_contra hne; exact hnb (h.adj_a0 hb' hne)
    subst eak eb1
    have hq2 : qs.length = 2 := by
      have hpq := List.length_pos_iff.mpr h.hq.1
      have hc : Gᶜ.Adj a b := (compl_adj_iff).mpr ⟨h.ne.symm, hab⟩
      rw [← last_eq_getElem h.hkq hpq, ← head_eq_getElem h.h1q hpq,
        ip_adj_iff h.hq (by omega) hpq] at hc
      omega
    have hint : ∀ x ∈ r, x ≠ a₀ → x ≠ b₀ → ¬ G.Adj a x ∧ ¬ G.Adj b x := by
      intro x hx hxa hxb
      obtain ⟨t, ht, rfl⟩ := exists_index hx
      have ht0 : t ≠ 0 := by
        rintro rfl; exact hxa (head_eq_getElem c.hr.hd hpos)
      have htl : t ≠ r.length - 1 := by
        rintro rfl; exact hxb (last_eq_getElem c.hr.tl hpos)
      have hPt : (a1 :: (r ++ [b1]))[t + 1]? = some r[t] := by
        rw [List.getElem?_cons_succ, List.getElem?_append_left ht, List.getElem?_eq_getElem ht]
      constructor
      · intro e; have := (hA _ _ hPt).mp e; rw [hPlen] at this; omega
      · intro e; have := (hB _ _ hPt).mp e; rw [hPlen] at this; omega
    have hsc := sc_ext2 c.hS (h.out h.qkmem).1 (h.out h.q1mem).1 h.ne.symm ha1A hb1B
      (h.Bcomp h.qkmem h.ne.symm b1 hb1B) (hQa1 b h.q1mem).symm hka1 hq1b1 hab
      hab1
    have hban := ban_extend c.hr {a} {b} ∅
      (by
        intro x hx hx'
        simp only [Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at hx'
        rcases hx' with rfl | rfl
        · exact (h.out h.qkmem).2 hx
        · exact (h.out h.q1mem).2 hx)
      (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact (h.adj_a0 h.qkmem h.ne.symm).symm)
      (by
        intro x hx
        simp only [Set.union_empty, Set.mem_singleton_iff] at hx
        subst hx; exact fun e => ha e.symm)
      (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact (h.adj_b0 h.q1mem h.ne).symm)
      (by
        intro x hx
        simp only [Set.union_empty, Set.mem_singleton_iff] at hx
        subst hx; exact fun e => hb e.symm)
      (by
        intro x hx hxa hxb s hs
        simp only [Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact fun e => (hint x hx hxa hxb).1 e.symm
        · exact fun e => (hint x hx hxa hxb).2 e.symm)
    refine max_contra c.hK {a} {b} ∅ hsc hban.isBanister ?_ ⟨a, Or.inl (Or.inl rfl)⟩
    intro x hx
    simp only [Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (h.out h.qkmem).1
    · exact (h.out h.q1mem).1
  · rw [hPlen] at hl4; omega
theorem H5.lastRS (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (hA : ∀ a ∈ A, ¬ G.Adj qₖ a) :
    IsRightStar G A C B qₖ := by
  have c := h.c
  have ⟨hS, hr⟩ := h.out h.qkmem
  have hBk := h.Bcomp h.qkmem h.ne.symm
  have hak := h.adj_a0 h.qkmem h.ne.symm
  obtain ⟨b, hb⟩ := sc_Bne c.hS
  rcases W_all c hS hr with ⟨⟨-, -, hloc⟩, -⟩ | ⟨hM, -⟩ | ⟨hL, -⟩ | ⟨hR, -⟩
  · exfalso
    have hbX : b ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj qₖ x} := ⟨Or.inl (Or.inl (Or.inr hb)), hBk b hb⟩
    have haX : a₀ ∈ {x | (x ∈ A ∪ B ∪ C ∨ x ∈ r) ∧ G.Adj qₖ x} := ⟨Or.inr c.hr.mem_a, hak⟩
    rcases hloc with h' | h' | h' | h'
    · exact c.hr.out _ c.hr.mem_a (h' haX)
    · exact c.hr.out _ (h' hbX) (Or.inl (Or.inr hb))
    · rcases h' hbX with h'' | h''
      · exact Set.disjoint_left.mp (sc_dAB c.hS) h'' hb
      · exact c.hr.out _ c.hr.mem_a (Set.mem_singleton_iff.mp h'' ▸ Or.inl (Or.inr hb))
    · rcases h' haX with h'' | h''
      · exact c.hr.out _ c.hr.mem_a (Or.inl (Or.inr h''))
      · exact c.ne (Set.mem_singleton_iff.mp h'')
  · obtain ⟨-, -, ⟨a, ha, hka⟩, -⟩ := hM
    exact absurd hka (hA a ha)
  · exact absurd (hBk b hb) (hL.2.2 b (Or.inl hb))
  · exact hR
theorem H5.case3 (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : ¬ G.Adj q₁ a₀) (hb : ¬ G.Adj qₖ b₀) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qₖ := by
  have hA : ∀ a ∈ A, ¬ G.Adj qₖ a := fun a haA hka => h.case3A ha hb ⟨a, haA, hka⟩
  have hB : ∀ b ∈ B, ¬ G.Adj q₁ b := fun b hbB h1b => h.rev.case3A hb ha ⟨b, hbB, h1b⟩
  exact ⟨rightStar_rev.mp (h.rev.lastRS hB), h.lastRS hA⟩
end case3
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem get_app_rev {T R : List V} {i : ℕ} (hi : i < R.length) :
    (T ++ R.reverse)[T.length + i]? = R[R.length - 1 - i]? := by
  rw [List.getElem?_append_right (by omega), show T.length + i - T.length = i by omega,
    List.getElem?_reverse hi]
section case2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
  {a₀ b₀ : V} {qs : List V} {q₁ qₖ : V}
theorem Ctx.r1F (c : Ctx G A C B r a₀ b₀) :
    ∃ x ∈ r, x ≠ a₀ ∧ x ≠ b₀ ∧ G.Adj a₀ x := by
  have hpos : 0 < r.length := List.length_pos_iff.mpr c.hr.ip.1
  have h0 := head_eq_getElem c.hr.hd hpos
  have hl := last_eq_getElem c.hr.tl hpos
  have hlen := c.hlen
  have hnd := c.hr.ip.2.1
  refine ⟨r[1], List.getElem_mem _, ?_, ?_, ?_⟩
  · rw [← h0]; intro h; have := idx_inj hnd (by omega) hpos h; omega
  · rw [← hl]; intro h; have := idx_inj hnd (by omega) (by omega) h; omega
  · rw [← h0]; exact (ip_adj_iff c.hr.ip hpos (by omega)).mpr (Or.inl rfl)
theorem Ctx.r2F (c : Ctx G A C B r a₀ b₀) :
    ∃ x ∈ r, x ≠ a₀ ∧ x ≠ b₀ ∧ G.Adj b₀ x := by
  obtain ⟨x, hx, h1, h2, h3⟩ := c.rev.r1F
  exact ⟨x, List.mem_reverse.mp hx, h2, h1, h3⟩
theorem H5.odd2 (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : G.Adj q₁ a₀) (hb : ¬ G.Adj qₖ b₀) :
    Odd qs.length := by
  have c := h.c
  obtain ⟨b, hbB, hnb⟩ := h.q1_nB ha
  have hbS : b ∈ A ∪ B ∪ C := Or.inl (Or.inr hbB)
  have hb0b : b₀ ≠ b := fun e => c.hr.out _ c.hr.mem_b (e ▸ hbS)
  have ha0b : a₀ ≠ b := fun e => c.hr.out _ c.hr.mem_a (e ▸ hbS)
  have hQa : ∀ x ∈ qs, G.Adj x a₀ := by
    intro x hx
    by_cases hx1 : x = q₁
    · rw [hx1]; exact ha
    · exact h.adj_a0 hx hx1
  have hL : IsInducedPath Gᶜ [b₀, a₀, b] := by
    refine ip_cons (ip_pair ((compl_adj_iff).mpr ⟨ha0b, fun e => c.hr.ls.2.2 b (Or.inl hbB) e⟩))
      ?_ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨c.ne.symm, hb0b⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rw [compl_adj_iff, List.head?_cons, Option.some.injEq]
      rcases hx with hx | hx <;> rw [hx]
      · exact ⟨fun _ => rfl, fun _ => ⟨c.ne.symm, fun e => c.a0b0 e.symm⟩⟩
      · constructor
        · rintro ⟨-, hn⟩; exact absurd (c.hr.rs.2.1 b hbB) hn
        · intro e; exact absurd e ha0b
  have := h.anti hL
    (by
      intro x hx hx'
      have ⟨hxS, hxr⟩ := h.out hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with e | e | e <;> rw [e] at hxS hxr
      · exact hxr c.hr.mem_b
      · exact hxr c.hr.mem_a
      · exact hxS hbS)
    rfl rfl
    (by
      intro x hx y hy
      have ⟨hxS, hxr⟩ := h.out hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [compl_adj_iff]
      rcases hy with hy | hy | hy <;> rw [hy]
      · have hne : x ≠ b₀ := fun e => hxr (e ▸ c.hr.mem_b)
        constructor
        · rintro ⟨-, hn'⟩
          left; refine ⟨?_, rfl⟩
          by_contra hxk; exact hn' (h.adj_b0 hx hxk)
        · rintro (⟨e, -⟩ | ⟨-, e⟩)
          · rw [e]; exact ⟨e ▸ hne, hb⟩
          · exact absurd e hb0b
      · constructor
        · rintro ⟨-, hn'⟩; exact absurd (hQa x hx) hn'
        · rintro (⟨-, e⟩ | ⟨-, e⟩)
          · exact absurd e c.ne
          · exact absurd e ha0b
      · have hne : x ≠ b := fun e => hxS (e ▸ hbS)
        constructor
        · rintro ⟨-, hn'⟩
          right; refine ⟨?_, rfl⟩
          by_contra hx1; exact hn' (h.Bcomp hx hx1 _ hbB)
        · rintro (⟨-, e⟩ | ⟨e, -⟩)
          · exact absurd e.symm hb0b
          · rw [e]; exact ⟨e ▸ hne, hnb⟩)
    (by simp only [List.length_cons, List.length_nil]; have := h.len2; omega)
  simp only [List.length_cons, List.length_nil] at this
  rw [show qs.length + (0 + 1 + 1 + 1) = qs.length + 2 + 1 by omega, Nat.even_add_one] at this
  rw [← Nat.not_even_iff_odd]
  intro he; exact this (by rw [Nat.even_add]; simp [he])
theorem H5.exists_t (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : G.Adj q₁ a₀) :
    ∃ m, ∃ hm : m < r.length, 1 ≤ m ∧ m + 2 ≤ r.length ∧
      (∀ q ∈ qs, q ≠ qₖ → G.Adj r[m] q) ∧
      (∀ j (hj : j < r.length), m < j → j + 1 < r.length → ∃ q ∈ qs, q ≠ qₖ ∧ ¬ G.Adj r[j] q) := by
  have c := h.c
  have hpos : 0 < r.length := List.length_pos_iff.mpr c.hr.ip.1
  have h0 := head_eq_getElem c.hr.hd hpos
  have hl := last_eq_getElem c.hr.tl hpos
  have hlen := c.hlen
  have hnd := c.hr.ip.2.1
  have hX := list_connected (ip_dropLast h.hq h.len2)
  have hmemX : ∀ x, x ∈ qs.dropLast ↔ x ∈ qs ∧ x ≠ qₖ :=
    fun x => mem_dropLast_iff h.hq.2.1 h.hkq
  have hQa : ∀ x ∈ qs, G.Adj x a₀ := by
    intro x hx
    by_cases hx1 : x = q₁
    · rw [hx1]; exact ha
    · exact h.adj_a0 hx hx1
  have hex : ∃ i, ∃ hi : i < r.length, 0 < i ∧ i + 1 < r.length ∧
      ∀ q ∈ qs, q ≠ qₖ → G.Adj r[i] q := by
    by_contra hno
    push Not at hno
    obtain ⟨a, haA⟩ := sc_Ane c.hS
    have hce : ¬ SPGT.HasCompleteEdge G {x | x ∈ qs.dropLast} r := by
      rintro ⟨i, u, w, hu, hw, hcu, hcw⟩
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hu
      obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hw
      by_cases hi0 : i = 0
      · subst hi0
        obtain ⟨q, hq, hqk, hn⟩ := hno 1 hi' (by omega) (by omega)
        exact hn (hcw q ((hmemX q).mpr ⟨hq, hqk⟩))
      · obtain ⟨q, hq, hqk, hn⟩ := hno i hi (by omega) (by omega)
        exact hn (hcu q ((hmemX q).mpr ⟨hq, hqk⟩))
    obtain ⟨p, ⟨i, hi0, hi1, hip⟩, hap⟩ := SPGT.Tools.lemma_2_2 G c.hG {x | x ∈ qs.dropLast} hX r
      (ipM c.hr.ip)
      (fun v hv hvq => (h.out ((hmemX v).mp hvq).1).2 hv) c.hodd a₀ b₀ c.hr.hd c.hr.tl
      (fun q hq => (hQa q ((hmemX q).mp hq).1).symm)
      (fun q hq => (h.adj_b0 ((hmemX q).mp hq).1 ((hmemX q).mp hq).2).symm) hce a
      (fun q hq => (h.Acomp ((hmemX q).mp hq).1 ((hmemX q).mp hq).2 a haA).symm)
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hip
    refine c.hr.int r[i] (List.getElem_mem hi) ?_ ?_ a (Or.inl (Or.inl haA)) hap.symm
    · rw [← h0]; intro e; have := idx_inj hnd hi hpos e; omega
    · rw [← hl]; intro e; have := idx_inj hnd hi (by omega) e; omega
  obtain ⟨i, hi, hi0, hi1, hic⟩ := hex
  obtain ⟨m, hm, ⟨hma, hmb, hmc⟩, hmax⟩ := exists_max_idx r
    (fun x => x ≠ a₀ ∧ x ≠ b₀ ∧ ∀ q ∈ qs, q ≠ qₖ → G.Adj x q)
    ⟨i, hi, by rw [← h0]; intro e; have := idx_inj hnd hi hpos e; omega,
      by rw [← hl]; intro e; have := idx_inj hnd hi (by omega) e; omega, hic⟩
  have hm0 : m ≠ 0 := by rintro rfl; exact hma h0
  have hml : m ≠ r.length - 1 := by rintro rfl; exact hmb hl
  refine ⟨m, hm, by omega, by omega, hmc, ?_⟩
  intro j hj hmj hj1
  have := hmax j hj hmj
  have hja : r[j] ≠ a₀ := by rw [← h0]; intro e; have := idx_inj hnd hj hpos e; omega
  have hjb : r[j] ≠ b₀ := by rw [← hl]; intro e; have := idx_inj hnd hj (by omega) e; omega
  push Not at this
  obtain ⟨q, hq, hqk, hn⟩ := this hja hjb
  exact ⟨q, hq, hqk, hn⟩
theorem H5.t_qk (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : G.Adj q₁ a₀) (hb : ¬ G.Adj qₖ b₀)
    {m : ℕ} (hm : m < r.length) (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ r.length)
    (htc : ∀ q ∈ qs, q ≠ qₖ → G.Adj r[m] q) : G.Adj r[m] qₖ := by
  have c := h.c
  have hodd := h.odd2 ha hb
  have hpos : 0 < r.length := List.length_pos_iff.mpr c.hr.ip.1
  have h0 := head_eq_getElem c.hr.hd hpos
  have hl := last_eq_getElem c.hr.tl hpos
  have hnd := c.hr.ip.2.1
  have hta : r[m] ≠ a₀ := by rw [← h0]; intro e; have := idx_inj hnd hm hpos e; omega
  have htb : r[m] ≠ b₀ := by rw [← hl]; intro e; have := idx_inj hnd hm (by omega) e; omega
  have htr : r[m] ∈ r := List.getElem_mem hm
  by_contra hn
  obtain ⟨b, hbB, hnb⟩ := h.q1_nB ha
  have hbS : b ∈ A ∪ B ∪ C := Or.inl (Or.inr hbB)
  have htbne : r[m] ≠ b := fun e => c.hr.out _ htr (e ▸ hbS)
  have hL : IsInducedPath Gᶜ [r[m], b] :=
    ip_pair ((compl_adj_iff).mpr ⟨htbne, c.hr.int _ htr hta htb b hbS⟩)
  have := h.anti hL
    (by
      intro x hx hx'
      have ⟨hxS, hxr⟩ := h.out hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with e | e <;> rw [e] at hxS hxr
      · exact hxr htr
      · exact hxS hbS)
    rfl rfl
    (by
      intro x hx y hy
      have ⟨hxS, hxr⟩ := h.out hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [compl_adj_iff]
      rcases hy with hy | hy <;> rw [hy]
      · have hne : x ≠ r[m] := fun e => hxr (e ▸ htr)
        constructor
        · rintro ⟨-, hn'⟩
          left; refine ⟨?_, rfl⟩
          by_contra hxk; exact hn' (htc x hx hxk).symm
        · rintro (⟨e, -⟩ | ⟨-, e⟩)
          · rw [e]; exact ⟨e ▸ hne, fun e' => hn e'.symm⟩
          · exact absurd e htbne
      · have hne : x ≠ b := fun e => hxS (e ▸ hbS)
        constructor
        · rintro ⟨-, hn'⟩
          right; refine ⟨?_, rfl⟩
          by_contra hx1; exact hn' (h.Bcomp hx hx1 _ hbB)
        · rintro (⟨-, e⟩ | ⟨e, -⟩)
          · exact absurd e.symm htbne
          · rw [e]; exact ⟨e ▸ hne, hnb⟩)
    (by simp only [List.length_cons, List.length_nil]; have := h.len2; omega)
  simp only [List.length_cons, List.length_nil] at this
  rw [show qs.length + (0 + 1 + 1) = qs.length + 2 by omega] at this
  have he : Even qs.length := (Nat.even_add.mp this).mpr (by decide)
  exact (Nat.not_even_iff_odd.mpr hodd) he
theorem H5.q1LS (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : G.Adj q₁ a₀) (hb : ¬ G.Adj qₖ b₀)
    {t : V} (htr : t ∈ r) (hta : t ≠ a₀) (htb : t ≠ b₀) (htQ : ∀ q ∈ qs, G.Adj t q) :
    IsLeftStar G A C B q₁ := by
  have c := h.c
  by_contra hL
  obtain ⟨b, hbB, hnb⟩ := h.q1_nB ha
  have hQa : ∀ x ∈ qs, G.Adj x a₀ := by
    intro x hx
    by_cases hx1 : x = q₁
    · rw [hx1]; exact ha
    · exact h.adj_a0 hx hx1
  obtain ⟨x1, hx1r, hx1a, hx1b, hx1⟩ := c.r1F
  obtain ⟨x2, hx2r, hx2a, hx2b, hx2⟩ := c.r2F
  apply StrongPerfectGraph.OddPrism.no_anticonnected_breaking_set G c.hG c.hK4 c.hprism A C B
    c.hS {x | x ∈ r ∧ x ≠ a₀ ∧ x ≠ b₀}
    (by rintro x ⟨hx, -, -⟩; exact c.hr.out x hx)
    (interior_connected c.hr.ip c.hr.hd c.hr.tl)
    (by rintro f ⟨hf, h1, h2⟩ s hs; exact c.hr.int f hf h1 h2 s hs)
  refine ⟨{x | x ∈ qs}, ?_, list_connected h.hq,
    ⟨b₀, c.hr.rs, ⟨x2, ⟨hx2r, hx2a, hx2b⟩, hx2⟩, qₖ, h.qkmem, fun e => hb e.symm⟩,
    ⟨b, hbB, q₁, h.q1mem, fun e => hnb e.symm⟩,
    ⟨a₀, c.hr.ls, ⟨x1, ⟨hx1r, hx1a, hx1b⟩, hx1⟩, fun q hq => (hQa q hq).symm⟩,
    fun q hq => ⟨t, ⟨htr, hta, htb⟩, (htQ q hq).symm⟩,
    fun q hq => h.hasS hq, ?_⟩
  · intro q hq hq'
    rcases hq' with hq' | ⟨hq', -⟩
    · exact (h.out hq).1 hq'
    · exact (h.out hq).2 hq'
  · intro q hq hLq
    by_cases hq1 : q = q₁
    · rw [hq1] at hLq; exact hL hLq
    · exact h.notLS hq hq1 hLq
theorem H5.qk_A (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (hR : ¬ IsRightStar G A C B qₖ) :
    ∃ a ∈ A, G.Adj qₖ a := by
  by_contra hA
  push Not at hA
  exact hR (h.lastRS hA)
theorem H5.step_short (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (hb : ¬ G.Adj qₖ b₀)
    (hL1 : IsLeftStar G A C B q₁) (hodd : Odd qs.length)
    {m : ℕ} (hm : m < r.length) (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ r.length)
    (htQ : ∀ q ∈ qs, G.Adj r[m] q)
    (hmax : ∀ j (hj : j < r.length), m < j → j + 1 < r.length → ∃ q ∈ qs, ¬ G.Adj r[j] q)
    {T₁ T₂ : List V} {a1 b1 a2 b2 : V} (hst : StepData G A C B T₁ T₂ a1 b1 a2 b2)
    (hka1 : G.Adj qₖ a1) :
    T₁.length = 2 ∧ r.length = m + 3 ∧
      (∀ q ∈ qs, q ≠ q₁ → G.Adj (r[m + 1]'(by omega)) q) ∧ ¬ G.Adj (r[m + 1]'(by omega)) q₁ := by
  have c := h.c
  have hpos : 0 < r.length := List.length_pos_iff.mpr c.hr.ip.1
  have h0 := head_eq_getElem c.hr.hd hpos
  have hnd := c.hr.ip.2.1
  have hT1 := hst.r1.len c.hS
  have hT1p : 0 < T₁.length := by omega
  have eT0 := head_eq_getElem hst.r1.hd hT1p
  have eTl := last_eq_getElem hst.r1.tl hT1p
  have hb1S : b1 ∈ A ∪ B ∪ C := hst.r1.mem_S c.hS hst.r1.mem_b
  have hb0b1 : b₀ ≠ b1 := fun e => c.hr.out _ c.hr.mem_b (e ▸ hb1S)
  have hq1S := (h.out h.q1mem).1
  have hP : IsInducedPath G (T₁ ++ (r.drop m).reverse) := by
    refine ip_append hst.r1.ip (ip_reverse (ip_drop c.hr.ip hm)) ?_ ?_
    · intro x hx hx'
      rw [List.mem_reverse] at hx'
      exact ban_rung_disj c.hS c.hr hst.r1 x (List.mem_of_mem_drop hx') hx
    · intro x hx y hy
      rw [List.mem_reverse] at hy
      rw [List.head?_reverse, last_drop hm c.hr.tl, hst.r1.tl, G.adj_comm,
        ban_rung_adj c.hS c.hr hst.r1 y (List.mem_of_mem_drop hy) x hx]
      simp only [Option.some.injEq]
      constructor
      · rintro (⟨e, -⟩ | ⟨e1, e2⟩)
        · exfalso
          obtain ⟨s, hs, hms, rfl⟩ := mem_drop_idx.mp hy
          rw [← h0] at e; have := idx_inj hnd hs hpos e; omega
        · exact ⟨e2.symm, e1.symm⟩
      · rintro ⟨e1, e2⟩; exact Or.inr ⟨e2.symm, e1.symm⟩
  have hPlen : (T₁ ++ (r.drop m).reverse).length = T₁.length + (r.length - m) := by simp
  have hPr : ∀ i, i < r.length - m →
      (T₁ ++ (r.drop m).reverse)[T₁.length + i]? = r[r.length - 1 - i]? := by
    intro i hi
    rw [get_app_rev (by simp; omega), List.getElem?_drop, List.length_drop]
    congr 1 <;> omega
  have hPT : ∀ i, i < T₁.length → (T₁ ++ (r.drop m).reverse)[i]? = T₁[i]? :=
    fun i hi => List.getElem?_append_left hi
  have hQ : IsInducedPath Gᶜ (b1 :: (qs ++ [b₀])) := by
    refine ip_cons (ip_append_single h.hq (fun e => (h.out e).2 c.hr.mem_b) ?_) ?_ ?_
    · intro x hx
      rw [compl_adj_iff, h.hkq, Option.some.injEq]
      constructor
      · rintro ⟨-, hn⟩; by_contra hne; exact hn (h.adj_b0 hx (Ne.symm hne))
      · intro e; rw [← e]; exact ⟨fun e' => (h.out h.qkmem).2 (e' ▸ c.hr.mem_b), hb⟩
    · rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun e => (h.out e).1 hb1S, fun e => hb0b1 e.symm⟩
    · intro x hx
      rw [compl_adj_iff, List.head?_append, h.h1q]
      simp only [Option.some_or, Option.some.injEq]
      rcases List.mem_append.mp hx with hx | hx
      · constructor
        · rintro ⟨-, hn⟩; by_contra hne; exact hn (h.Bcomp hx (Ne.symm hne) b1 hst.r1.hb).symm
        · intro e; rw [← e]
          exact ⟨fun e' => hq1S (e' ▸ hb1S), fun e' => hL1.2.2 b1 (Or.inl hst.r1.hb) e'.symm⟩
      · rw [List.mem_singleton.mp hx]
        constructor
        · rintro ⟨-, hn⟩; exact absurd (c.hr.rs.2.1 b1 hst.r1.hb).symm hn
        · intro e; exact absurd (e ▸ h.q1mem) (fun e' => (h.out e').2 c.hr.mem_b)
  have hk1 : 1 ≤ T₁.length - 1 := by omega
  have hps : (T₁ ++ (r.drop m).reverse)[T₁.length - 1]? = some b1 := by
    rw [hPT _ (by omega), List.getElem?_eq_getElem (by omega), eTl]
  have hps1 : (T₁ ++ (r.drop m).reverse)[T₁.length - 1 + 1]? = some b₀ := by
    rw [show T₁.length - 1 + 1 = T₁.length + 0 by omega, hPr 0 (by omega),
      show r.length - 1 - 0 = r.length - 1 by omega, ← List.getLast?_eq_getElem?, c.hr.tl]
  have hpq1 : qs[0]? = some q₁ := by rw [← List.head?_eq_getElem?]; exact h.h1q
  have h32 := SPGT.Tools.lemma_3_2 G c.hG (T₁ ++ (r.drop m).reverse) qs (ipM hP)
    (T₁.length - 1) hk1 (by rw [hPlen]; omega) b1 b₀ hps hps1 hQ hodd h.len2
    (by
      intro q hq
      refine ⟨0, a1, by omega, by rw [hPT 0 hT1p, List.getElem?_eq_getElem hT1p, eT0], ?_⟩
      by_cases hqk : q = qₖ
      · rw [hqk]; exact hka1
      · exact h.Acomp hq hqk a1 hst.r1.ha)
    (by
      intro q hq
      refine ⟨T₁.length + (r.length - m - 1), r[m], by omega, ?_, (htQ q hq).symm⟩
      rw [hPr _ (by omega), List.getElem?_eq_getElem (by omega)]
      congr 2 <;> omega)
  have hint : T₁.length ≥ 3 → ∀ p, (T₁ ++ (r.drop m).reverse)[T₁.length - 1 - 1]? = some p →
      ¬ G.Adj p q₁ := by
    intro h3 p hp
    rw [hPT _ (by omega)] at hp
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    have hne : T₁[T₁.length - 1 - 1] ≠ a1 := by
      rw [← eT0]; intro e; have := idx_inj hst.r1.ip.2.1 hlt hT1p e; omega
    intro e
    exact hL1.2.2 _ (hst.r1.memBC c.hS (List.getElem_mem hlt) hne) e.symm
  rcases h32 with ⟨hk2, hpat⟩ | ⟨hk4, hpat⟩
  · exfalso
    obtain ⟨p, hp⟩ : ∃ p, (T₁ ++ (r.drop m).reverse)[T₁.length - 1 - 1]? = some p := by
      rw [hPT _ (by omega), List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩
    have := (hpat (T₁.length - 1 - 1) p 0 q₁ (by omega) (by omega) hp hpq1)
    have hlq := h.len2
    exact hint (by omega) p hp (by by_contra hn; have := this.mp hn; omega)
  rw [hPlen] at hk4
  have hT2 : T₁.length = 2 := by
    by_contra hne
    obtain ⟨p, hp⟩ : ∃ p, (T₁ ++ (r.drop m).reverse)[T₁.length - 1 - 1]? = some p := by
      rw [hPT _ (by omega), List.getElem?_eq_getElem (by omega)]; exact ⟨_, rfl⟩
    have := (hpat (T₁.length - 1 - 1) p 0 q₁ (by omega) (by omega) hp hpq1)
    exact hint (by omega) p hp (by by_contra hn; have := this.mp hn; omega)
  have hr3 : r.length = m + 3 := by
    by_contra hne
    have hjl : r.length - 3 < r.length := by omega
    obtain ⟨q, hq, hn⟩ := hmax (r.length - 3) hjl (by omega) (by omega)
    obtain ⟨j, hj, rfl⟩ := exists_index hq
    have hp : (T₁ ++ (r.drop m).reverse)[T₁.length - 1 + 3]? = some r[r.length - 3] := by
      rw [show T₁.length - 1 + 3 = T₁.length + 2 by omega, hPr 2 (by omega),
        List.getElem?_eq_getElem (by omega)]
      congr 2 <;> omega
    have := hpat (T₁.length - 1 + 3) _ j qs[j] (by omega) (by omega) hp
      (List.getElem?_eq_getElem hj)
    exact hn (by by_contra hn'; have := this.mp hn'; omega)
  have hpu : (T₁ ++ (r.drop m).reverse)[T₁.length - 1 + 2]? = some (r[m + 1]'(by omega)) := by
    rw [show T₁.length - 1 + 2 = T₁.length + 1 by omega, hPr 1 (by omega),
      List.getElem?_eq_getElem (by omega)]
    congr 2 <;> omega
  refine ⟨hT2, hr3, ?_, ?_⟩
  · intro q hq hq1
    obtain ⟨j, hj, rfl⟩ := exists_index hq
    have hj0 : j ≠ 0 := by
      rintro rfl
      exact hq1 (head_eq_getElem h.h1q (by omega))
    have := hpat (T₁.length - 1 + 2) _ j qs[j] (by omega) (by omega) hpu
      (List.getElem?_eq_getElem hj)
    by_contra hn
    have := this.mp hn
    omega
  · have := hpat (T₁.length - 1 + 2) _ 0 q₁ (by omega) (by omega) hpu hpq1
    intro e
    have h' := this.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    exact h' e
end case2
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13D
open StrongPerfectGraph.OddPrism
variable {V : Type*}
theorem hole_append {G : SimpleGraph V} {l₁ l₂ : List V} (h1 : IsInducedPath G l₁)
    (h2 : IsInducedPath G l₂) (hd : ∀ x ∈ l₁, x ∉ l₂)
    (hadj : ∀ x ∈ l₁, ∀ y ∈ l₂, G.Adj x y ↔
      (l₁.getLast? = some x ∧ l₂.head? = some y) ∨ (l₁.head? = some x ∧ l₂.getLast? = some y))
    (h4 : 4 ≤ l₁.length + l₂.length) : StrongPerfectGraph.Main.IsHole G (l₁ ++ l₂) := by
  have hp1 : 0 < l₁.length := List.length_pos_iff.mpr h1.1
  have hp2 : 0 < l₂.length := List.length_pos_iff.mpr h2.1
  have e1 : ∀ i (hi : i < l₁.length), l₁.getLast? = some l₁[i] ↔ i + 1 = l₁.length := by
    intro i hi
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj]
    constructor
    · intro e; have := idx_inj h1.2.1 (by omega) hi e; omega
    · intro e; congr 1; omega
  have e2 : ∀ i (hi : i < l₁.length), l₁.head? = some l₁[i] ↔ i = 0 := by
    intro i hi
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp1, Option.some_inj]
    constructor
    · intro e; have := idx_inj h1.2.1 hp1 hi e; omega
    · intro e; subst e; rfl
  have e3 : ∀ j (hj : j < l₂.length), l₂.head? = some l₂[j] ↔ j = 0 := by
    intro i hi
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp2, Option.some_inj]
    constructor
    · intro e; have := idx_inj h2.2.1 hp2 hi e; omega
    · intro e; subst e; rfl
  have e4 : ∀ j (hj : j < l₂.length), l₂.getLast? = some l₂[j] ↔ j + 1 = l₂.length := by
    intro i hi
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some_inj]
    constructor
    · intro e; have := idx_inj h2.2.1 (by omega) hi e; omega
    · intro e; congr 1; omega
  have key : ∀ i j (hi : i < l₁.length) (hj : j < l₂.length),
      G.Adj l₁[i] l₂[j] ↔ (i + 1 = l₁.length ∧ j = 0) ∨ (i = 0 ∧ j + 1 = l₂.length) := by
    intro i j hi hj
    rw [hadj _ (List.getElem_mem hi) _ (List.getElem_mem hj), e1 i hi, e2 i hi, e3 j hj, e4 j hj]
  refine ⟨by simp; omega, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨h1.2.1, h2.2.1, fun x hx y hy e => hd x hx (e ▸ hy)⟩
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem, List.length_append]
    rw [SPGT.RR.succ_mod_eq' hi, SPGT.RR.succ_mod_eq' hj]
    rcases Nat.lt_or_ge i.1 l₁.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 l₁.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl, ip_adj_iff h1 hil hjl]
      split_ifs <;> omega
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ _ hil (by omega)]
      split_ifs <;> omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ _ hjl (by omega)]
      split_ifs <;> omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl,
        ip_adj_iff h2 (by omega) (by omega)]
      split_ifs <;> omega
theorem cover_contra {G : SimpleGraph V} {L : List V} {X : Set V} {n : ℕ} (hn : 2 ≤ n)
    (hlen : L.length = n + 4)
    (hcls : ∀ i v, L[i]? = some v →
      (StrongPerfectGraph.Main.IsCompleteTo G v X ↔ i = 0 ∨ i + 1 = L.length))
    (hcov : ∀ x ∈ X, ∃ i v, (i = n ∨ i = n + 1) ∧ L[i]? = some v ∧ G.Adj x v)
    (hres : SPGT.HasCompleteEdge G X L ∨
      (∃ x ∈ X, ∀ i v, L[i]? = some v → (G.Adj x v ↔ i = 0 ∨ i + 1 = L.length)) ∨
      (∃ a ∈ X, ∃ b ∈ X, SPGT.IsLeap G L a b)) : False := by
  rcases hres with ⟨i, u, w, hu, hw, hcu, hcw⟩ | ⟨x, hx, hxa⟩ | ⟨a, ha, b, -, hab⟩
  · have h1 := (hcls i u hu).mp hcu
    have h2 := (hcls (i + 1) w hw).mp hcw
    have h3 := (List.getElem?_eq_some_iff.mp hw).1
    omega
  · obtain ⟨i, v, hi, hv, hadj⟩ := hcov x hx
    have := (hxa i v hv).mp hadj
    omega
  · obtain ⟨i, v, hi, hv, hadj⟩ := hcov a ha
    have := (hab.2.1 i v hv).mp hadj
    omega
section nbs
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
  {a₀ b₀ : V} {qs : List V} {q₁ qₖ : V}
theorem H5.no_bad_step (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : G.Adj q₁ a₀)
    (hb : ¬ G.Adj qₖ b₀) (hL1 : IsLeftStar G A C B q₁) (hodd : Odd qs.length)
    {m : ℕ} (hm : m < r.length) (hm1 : 1 ≤ m) (hm2 : m + 2 ≤ r.length)
    (htQ : ∀ q ∈ qs, G.Adj r[m] q)
    (hmax : ∀ j (hj : j < r.length), m < j → j + 1 < r.length → ∃ q ∈ qs, ¬ G.Adj r[j] q)
    {T₁ T₂ : List V} {a1 b1 a2 b2 : V} (hst : StepData G A C B T₁ T₂ a1 b1 a2 b2)
    (hka1 : G.Adj qₖ a1) : G.Adj qₖ a2 := by
  by_contra hka2
  have c := h.c
  obtain ⟨-, hr3, huQ, hu1⟩ := h.step_short hb hL1 hodd hm hm1 hm2 htQ hmax hst hka1
  have hpos : 0 < r.length := by omega
  have h0 := head_eq_getElem c.hr.hd hpos
  have hl := last_eq_getElem c.hr.tl hpos
  have hnd := c.hr.ip.2.1
  have hb0 : r[m + 2]'(by omega) = b₀ := by rw [← hl]; congr 1; omega
  have hT2 := hst.r2.len c.hS
  have hT2odd : Odd (T₂.length - 1) :=
    (banister_rung_odd G c.hG c.hprism A C B c.hS r c.hban).1 T₂ hst.r2.isRung
  have hT2e : Even T₂.length := even_of_odd_pred hT2odd (by omega)
  have hT2p : 0 < T₂.length := by omega
  have eT0 := head_eq_getElem hst.r2.hd hT2p
  have eTl := last_eq_getElem hst.r2.tl hT2p
  have hQa : ∀ x ∈ qs, G.Adj x a₀ := by
    intro x hx
    by_cases hx1 : x = q₁
    · rw [hx1]; exact ha
    · exact h.adj_a0 hx hx1
  have htr : r[m] ∈ r := List.getElem_mem hm
  have hur : r[m + 1]'(by omega) ∈ r := List.getElem_mem _
  have hta : r[m] ≠ a₀ := by rw [← h0]; intro e; have := idx_inj hnd hm hpos e; omega
  have htb : r[m] ≠ b₀ := by rw [← hb0]; intro e; have := idx_inj hnd hm (by omega) e; omega
  have hua : r[m + 1]'(by omega) ≠ a₀ := by
    rw [← h0]; intro e; have := idx_inj hnd (by omega) hpos e; omega
  have hub : r[m + 1]'(by omega) ≠ b₀ := by
    rw [← hb0]; intro e; have := idx_inj hnd (by omega) (by omega) e; omega
  have hat : G.Adj a₀ r[m] ↔ m = 1 := by
    rw [← h0, ip_adj_iff c.hr.ip hpos hm]; omega
  have hau : ¬ G.Adj a₀ (r[m + 1]'(by omega)) := by
    rw [← h0, ip_adj_iff c.hr.ip hpos (by omega)]; omega
  have hdrop : r.drop m = [r[m], r[m + 1]'(by omega), b₀] := by
    rw [← hb0]
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    rw [List.getElem_drop]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with e | e | e <;> subst e <;> rfl
  have hQip : IsInducedPath G [b₀, r[m + 1]'(by omega), r[m]] := by
    have := ip_reverse (ip_drop c.hr.ip hm)
    rw [hdrop] at this
    simpa using this
  have hQr : ∀ y ∈ [b₀, r[m + 1]'(by omega), r[m]], y ∈ r ∧ y ≠ a₀ := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with e | e | e <;> rw [e]
    · exact ⟨c.hr.mem_b, c.ne.symm⟩
    · exact ⟨hur, hua⟩
    · exact ⟨htr, hta⟩
  have hb2S : b2 ∈ A ∪ B ∪ C := hst.r2.mem_S c.hS hst.r2.mem_b
  have ha0T : a₀ ∉ T₂ := fun e => c.hr.out _ c.hr.mem_a (hst.r2.mem_S c.hS e)
  have hP : IsInducedPath G (a₀ :: T₂) := by
    refine ip_cons hst.r2.ip ha0T ?_
    intro x hx
    rw [ban_rung_adj c.hS c.hr hst.r2 a₀ c.hr.mem_a x hx, hst.r2.hd, Option.some.injEq]
    constructor
    · rintro (⟨-, e⟩ | ⟨e, -⟩)
      · exact e.symm
      · exact absurd e c.ne
    · intro e; exact Or.inl ⟨rfl, e.symm⟩
  have hPl : (a₀ :: T₂).getLast? = some b2 := by
    rw [List.getLast?_cons, hst.r2.tl]; rfl
  have hcross : ∀ x ∈ a₀ :: T₂, ∀ y ∈ [b₀, r[m + 1]'(by omega), r[m]],
      G.Adj x y ↔ (x = b2 ∧ y = b₀) ∨ (x = a₀ ∧ y = r[m] ∧ m = 1) := by
    intro x hx y hy
    obtain ⟨hyr, hya⟩ := hQr y hy
    rcases List.mem_cons.mp hx with ex | hxT
    · rw [ex]
      have hb2a : a₀ ≠ b2 := fun e => c.hr.out _ c.hr.mem_a (e ▸ hb2S)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with e | e | e <;> rw [e]
      · simp only [c.a0b0, false_iff, not_or, not_and]
        exact ⟨fun e' => absurd e' hb2a, fun _ e' => absurd e' (Ne.symm htb)⟩
      · simp only [hau, false_iff, not_or, not_and]
        exact ⟨fun e' => absurd e' hb2a, fun _ e' => absurd e' (by
          intro e2; have := idx_inj hnd (by omega) hm e2; omega)⟩
      · rw [hat]
        constructor
        · intro e'; exact Or.inr ⟨rfl, rfl, e'⟩
        · rintro (⟨e', e''⟩ | ⟨-, -, e'⟩)
          · exact absurd e'' htb
          · exact e'
    · have hxa : x ≠ a₀ := fun e => ha0T (e ▸ hxT)
      rw [G.adj_comm, ban_rung_adj c.hS c.hr hst.r2 y hyr x hxT]
      constructor
      · rintro (⟨e, -⟩ | ⟨e1, e2⟩)
        · exact absurd e hya
        · exact Or.inl ⟨e2, e1⟩
      · rintro (⟨e1, e2⟩ | ⟨e, -⟩)
        · exact Or.inr ⟨e2, e1⟩
        · exact absurd e hxa
  have hdisj : ∀ x ∈ a₀ :: T₂, x ∉ [b₀, r[m + 1]'(by omega), r[m]] := by
    intro x hx hx'
    obtain ⟨hxr, hxa⟩ := hQr x hx'
    rcases List.mem_cons.mp hx with ex | hxT
    · exact hxa ex
    · exact c.hr.out _ hxr (hst.r2.mem_S c.hS hxT)
  set L := (a₀ :: T₂) ++ [b₀, r[m + 1]'(by omega), r[m]] with hL
  have hLlen : L.length = T₂.length + 4 := by simp [hL]
  have hLT : ∀ i (hi : i < T₂.length), L[i + 1]? = T₂[i]? := by
    intro i hi
    rw [hL, List.getElem?_append_left (by simp; omega)]; rfl
  have hLn : L[T₂.length]? = some b2 := by
    rw [show T₂.length = (T₂.length - 1) + 1 by omega, hLT _ (by omega),
      List.getElem?_eq_getElem (by omega)]
    rw [← eTl]
  have hLe : ∀ j, L[T₂.length + 1 + j]? = [b₀, r[m + 1]'(by omega), r[m]][j]? := by
    intro j
    rw [hL, List.getElem?_append_right (by simp)]
    congr 1; simp
  have hX := list_connected h.hq
  have hcls : ∀ i v, L[i]? = some v →
      (StrongPerfectGraph.Main.IsCompleteTo G v {x | x ∈ qs} ↔ i = 0 ∨ i + 1 = L.length) := by
    intro i v hv
    rw [hLlen]
    have hil := (List.getElem?_eq_some_iff.mp hv).1
    rw [hLlen] at hil
    rcases Nat.lt_or_ge i (T₂.length + 1) with hi | hi
    · rcases i with _ | i
      · rw [hL] at hv
        simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        simp only [true_or, iff_true]
        intro x hx; exact (hQa x hx).symm
      · rw [hLT i (by omega)] at hv
        simp only [show i + 1 ≠ 0 by omega, false_or, show i + 1 + 1 ≠ T₂.length + 4 by omega,
          iff_false]
        have hvT : v ∈ T₂ := List.mem_of_getElem? hv
        intro hc
        by_cases hva : v = a2
        · exact hka2 (by rw [← hva]; exact (hc qₖ h.qkmem).symm)
        · exact hL1.2.2 v (hst.r2.memBC c.hS hvT hva) (hc q₁ h.q1mem).symm
    · obtain ⟨j, rfl⟩ : ∃ j, i = T₂.length + 1 + j := ⟨i - (T₂.length + 1), by omega⟩
      rw [hLe] at hv
      rcases j with _ | _ | _ | j
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        simp only [show T₂.length + 1 + 0 ≠ 0 by omega,
          show T₂.length + 1 + 0 + 1 ≠ T₂.length + 4 by omega, or_self, iff_false]
        intro hc; exact hb (hc qₖ h.qkmem).symm
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        simp only [show T₂.length + 1 + (0 + 1) ≠ 0 by omega,
          show T₂.length + 1 + (0 + 1) + 1 ≠ T₂.length + 4 by omega, or_self, iff_false]
        intro hc; exact hu1 (hc q₁ h.q1mem)
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        simp only [show T₂.length + 1 + (0 + 1 + 1) + 1 = T₂.length + 4 by omega, or_true,
          iff_true]
        intro x hx; exact htQ x hx
      · simp at hv
  have hcov : ∀ x ∈ {x | x ∈ qs}, ∃ i v, (i = T₂.length ∨ i = T₂.length + 1) ∧ L[i]? = some v ∧
      G.Adj x v := by
    intro x hx
    by_cases hxk : x = qₖ
    · refine ⟨T₂.length, b2, Or.inl rfl, hLn, ?_⟩
      rw [hxk]; exact h.Bcomp h.qkmem h.ne.symm b2 hst.r2.hb
    · refine ⟨T₂.length + 1, b₀, Or.inr rfl, ?_, h.adj_b0 hx hxk⟩
      have := hLe 0
      simpa using this
  have hLX : ∀ v ∈ L, v ∉ {x | x ∈ qs} := by
    intro v hv hvq
    obtain ⟨hvS, hvr⟩ := h.out hvq
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_cons.mp hv with e | hvT
      · exact hvr (e ▸ c.hr.mem_a)
      · exact hvS (hst.r2.mem_S c.hS hvT)
    · exact hvr (hQr v hv).1
  apply cover_contra (G := G) (L := L) (X := {x | x ∈ qs}) (n := T₂.length) hT2 hLlen hcls hcov
  rcases Nat.lt_or_ge 1 m with hm2' | hm1'
  · 
    have hLip : IsInducedPath G L := by
      refine ip_append hP hQip hdisj ?_
      intro x hx y hy
      rw [hcross x hx y hy, hPl]
      simp only [Option.some.injEq, List.head?_cons]
      constructor
      · rintro (⟨e1, e2⟩ | ⟨-, -, e⟩)
        · exact ⟨e1.symm, e2.symm⟩
        · omega
      · rintro ⟨e1, e2⟩; exact Or.inl ⟨e1.symm, e2.symm⟩
    rcases SPGT.Tools.lemma_2_1 G c.hG {x | x ∈ qs} hX L (ipM hLip) hLX
      (by rw [hLlen]; rw [show T₂.length + 4 - 1 = T₂.length + 3 by omega]
          exact Even.add_odd hT2e (by decide))
      a₀ (r[m]) (by rw [hL]; rfl) (by rw [hL, List.getLast?_append]; simp)
      (fun x hx => (hQa x hx).symm) (fun x hx => htQ x hx) with h' | ⟨-, h'⟩ | ⟨h', -⟩
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
    · omega
  · 
    have hm' : m = 1 := by omega
    have hLh : StrongPerfectGraph.Main.IsHole G L := by
      refine hole_append hP hQip hdisj ?_ (by simp only [List.length_cons, List.length_nil]; omega)
      intro x hx y hy
      rw [hcross x hx y hy, hPl]
      simp only [Option.some.injEq, List.head?_cons]
      rw [show ([b₀, r[m + 1]'(by omega), r[m]] : List V).getLast? = some r[m] by simp]
      simp only [Option.some.injEq]
      constructor
      · rintro (⟨e1, e2⟩ | ⟨e1, e2, -⟩)
        · exact Or.inl ⟨e1.symm, e2.symm⟩
        · exact Or.inr ⟨e1.symm, e2.symm⟩
      · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact Or.inl ⟨e1.symm, e2.symm⟩
        · exact Or.inr ⟨e1.symm, e2.symm, hm'⟩
    rcases SPGT.Tools.lemma_2_10 G c.hG {x | x ∈ qs} hX L hLh (by rw [hLlen]; omega) hLX hcls
      with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
end nbs
section compl
theorem step2 {H : SimpleGraph V} {A' C' B' : Set V} {x1 y1 x2 y2 : V} (hx1 : x1 ∈ A')
    (hy1 : y1 ∈ B') (hx2 : x2 ∈ A') (hy2 : y2 ∈ B')
    (e1 : H.Adj x1 y1) (e2 : H.Adj x2 y2) (f1 : H.Adj x1 x2) (f2 : H.Adj y1 y2)
    (n1 : ¬ H.Adj x1 y2) (n2 : ¬ H.Adj y1 x2) (d1 : x1 ≠ y2) (d2 : y1 ≠ x2) :
    IsStep H A' C' B' [x1, y1] [x2, y2] := by
  have g1 := H.ne_of_adj e1
  have g2 := H.ne_of_adj e2
  have g3 := H.ne_of_adj f1
  have g4 := H.ne_of_adj f2
  refine ⟨⟨ip_pair e1, x1, y1, rfl, rfl, hx1, hy1, ?_⟩, ⟨ip_pair e2, x2, y2, rfl, rfl, hx2, hy2, ?_⟩,
    ?_, ?_⟩
  · intro z hz hzx hzy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with e | e
    · exact absurd e hzx
    · exact absurd e hzy
  · intro z hz hzx hzy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with e | e
    · exact absurd e hzx
    · exact absurd e hzy
  · intro z hz hz'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    rcases hz with e | e <;> rcases hz' with e' | e' <;> rw [e] at e'
    · exact g3 e'
    · exact d1 e'
    · exact d2 e'
    · exact g4 e'
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq]
    rcases hx with e | e <;> rcases hy with e' | e' <;> rw [e, e'] <;>
      simp [f1, f2, n1, n2, g1, g2, g1.symm, g2.symm]
theorem compl_sc {G : SimpleGraph V} {A B : Set V} {t u : V} (dAB : Disjoint A B)
    (hAne : A.Nonempty) (hpa : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b) (hpb : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b)
    (htA : t ∉ A) (htB : t ∉ B) (huA : u ∉ A) (huB : u ∉ B) (htu : G.Adj t u)
    (htS : ∀ s ∈ A ∪ B, ¬ G.Adj t s) (huS : ∀ s ∈ A ∪ B, ¬ G.Adj u s) :
    IsStepConnected Gᶜ (A ∪ {t}) ∅ (B ∪ {u}) := by
  have key : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b →
      IsStep Gᶜ (A ∪ {t}) ∅ (B ∪ {u}) [t, b] [a, u] := by
    intro a ha b hb hab
    have ta : t ≠ a := fun e => htA (e ▸ ha)
    have tb : t ≠ b := fun e => htB (e ▸ hb)
    have ua : u ≠ a := fun e => huA (e ▸ ha)
    have ub : u ≠ b := fun e => huB (e ▸ hb)
    refine step2 (Set.mem_union_right _ rfl) (Set.mem_union_left _ hb) (Set.mem_union_left _ ha)
      (Set.mem_union_right _ rfl) ?_ ?_ ?_ ?_ ?_ ?_ (G.ne_of_adj htu) (G.ne_of_adj hab).symm
    · exact compl_adj_iff.mpr ⟨tb, htS b (Or.inr hb)⟩
    · exact compl_adj_iff.mpr ⟨ua.symm, fun e => huS a (Or.inl ha) e.symm⟩
    · exact compl_adj_iff.mpr ⟨ta, htS a (Or.inl ha)⟩
    · exact compl_adj_iff.mpr ⟨ub.symm, fun e => huS b (Or.inr hb) e.symm⟩
    · exact fun e => (compl_adj_iff.mp e).2 htu
    · exact fun e => (compl_adj_iff.mp e).2 hab.symm
  have tu : t ≠ u := G.ne_of_adj htu
  have dAB' : Disjoint (A ∪ {t}) (B ∪ {u}) := by
    rw [Set.disjoint_left]
    rintro z (hz | hz) (hz' | hz')
    · exact Set.disjoint_left.mp dAB hz hz'
    · rw [Set.mem_singleton_iff.mp hz'] at hz; exact huA hz
    · rw [Set.mem_singleton_iff.mp hz] at hz'; exact htB hz'
    · exact tu ((Set.mem_singleton_iff.mp hz).symm.trans (Set.mem_singleton_iff.mp hz'))
  have memb : ∀ v ∈ (A ∪ {t}) ∪ (B ∪ {u}) ∪ ∅, ∃ r₁ r₂,
      IsStep Gᶜ (A ∪ {t}) ∅ (B ∪ {u}) r₁ r₂ ∧ (v ∈ r₁ ∨ v ∈ r₂) := by
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨b0, hb0, hab0⟩ := hpa a0 ha0
    intro v hv
    rcases hv with ((hv | hv) | (hv | hv)) | hv
    · obtain ⟨b, hb, hab⟩ := hpa v hv
      exact ⟨_, _, key v hv b hb hab, Or.inr (by simp)⟩
    · rw [Set.mem_singleton_iff.mp hv]
      exact ⟨_, _, key a0 ha0 b0 hb0 hab0, Or.inl (by simp)⟩
    · obtain ⟨a, ha, hab⟩ := hpb v hv
      exact ⟨_, _, key a ha v hv hab, Or.inl (by simp)⟩
    · rw [Set.mem_singleton_iff.mp hv]
      exact ⟨_, _, key a0 ha0 b0 hb0 hab0, Or.inr (by simp)⟩
    · exact absurd hv (Set.notMem_empty v)
  refine ⟨⟨dAB', Set.disjoint_empty _, Set.disjoint_empty _, ⟨t, Or.inr rfl⟩, ⟨u, Or.inr rfl⟩, ?_⟩,
    memb, ?_, ?_⟩
  · intro v hv
    obtain ⟨r₁, r₂, hs, hv'⟩ := memb v hv
    rcases hv' with hv' | hv'
    · exact ⟨r₁, ds_of_rung dAB' (Set.disjoint_empty _) (Set.disjoint_empty _) hs.1, hv'⟩
    · exact ⟨r₂, ds_of_rung dAB' (Set.disjoint_empty _) (Set.disjoint_empty _) hs.2.1, hv'⟩
  · intro X Y hX hY hXY hU
    have htXY : t ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    by_cases htX : t ∈ X
    · obtain ⟨y, hy⟩ := hY
      have hyA' : y ∈ A ∪ {t} := by rw [← hU]; exact Or.inr hy
      have hyt : y ≠ t := fun e => Set.disjoint_left.mp hXY htX (e ▸ hy)
      have hyA : y ∈ A := by
        rcases hyA' with h' | h'
        · exact h'
        · exact absurd (Set.mem_singleton_iff.mp h') hyt
      obtain ⟨b, hb, hyb⟩ := hpa y hyA
      exact ⟨_, _, key y hyA b hb hyb, ⟨t, htX, rfl⟩, ⟨y, hy, rfl⟩⟩
    · have htY : t ∈ Y := htXY.resolve_left htX
      obtain ⟨x, hx⟩ := hX
      have hxA' : x ∈ A ∪ {t} := by rw [← hU]; exact Or.inl hx
      have hxt : x ≠ t := fun e => htX (e ▸ hx)
      have hxA : x ∈ A := by
        rcases hxA' with h' | h'
        · exact h'
        · exact absurd (Set.mem_singleton_iff.mp h') hxt
      obtain ⟨b, hb, hxb⟩ := hpa x hxA
      exact ⟨_, _, step_symm (key x hxA b hb hxb), ⟨x, hx, rfl⟩, ⟨t, htY, rfl⟩⟩
  · intro X Y hX hY hXY hU
    have huXY : u ∈ X ∪ Y := by rw [hU]; exact Or.inr rfl
    by_cases huX : u ∈ X
    · obtain ⟨y, hy⟩ := hY
      have hyB' : y ∈ B ∪ {u} := by rw [← hU]; exact Or.inr hy
      have hyu : y ≠ u := fun e => Set.disjoint_left.mp hXY huX (e ▸ hy)
      have hyB : y ∈ B := by
        rcases hyB' with h' | h'
        · exact h'
        · exact absurd (Set.mem_singleton_iff.mp h') hyu
      obtain ⟨a, ha, hay⟩ := hpb y hyB
      exact ⟨_, _, step_symm (key a ha y hyB hay), ⟨u, huX, by simp⟩, ⟨y, hy, by simp⟩⟩
    · have huY : u ∈ Y := huXY.resolve_left huX
      obtain ⟨x, hx⟩ := hX
      have hxB' : x ∈ B ∪ {u} := by rw [← hU]; exact Or.inl hx
      have hxu : x ≠ u := fun e => huX (e ▸ hx)
      have hxB : x ∈ B := by
        rcases hxB' with h' | h'
        · exact h'
        · exact absurd (Set.mem_singleton_iff.mp h') hxu
      obtain ⟨a, ha, hax⟩ := hpb x hxB
      exact ⟨_, _, key a ha x hxB hax, ⟨x, hx, by simp⟩, ⟨u, huY, by simp⟩⟩
end compl
section case2b
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
  {a₀ b₀ : V} {qs : List V} {q₁ qₖ : V}
theorem H5.case2 (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) (ha : G.Adj q₁ a₀) (hb : ¬ G.Adj qₖ b₀) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qₖ := by
  have c := h.c
  have hodd := h.odd2 ha hb
  obtain ⟨m, hm, hm1, hm2, htc, hmax'⟩ := h.exists_t ha
  have htk := h.t_qk ha hb hm hm1 hm2 htc
  have htQ : ∀ q ∈ qs, G.Adj r[m] q := by
    intro q hq
    by_cases hqk : q = qₖ
    · rw [hqk]; exact htk
    · exact htc q hq hqk
  have hmax : ∀ j (hj : j < r.length), m < j → j + 1 < r.length → ∃ q ∈ qs, ¬ G.Adj r[j] q := by
    intro j hj h1 h2
    obtain ⟨q, hq, -, hn⟩ := hmax' j hj h1 h2
    exact ⟨q, hq, hn⟩
  have hpos : 0 < r.length := by omega
  have h0 := head_eq_getElem c.hr.hd hpos
  have hl := last_eq_getElem c.hr.tl hpos
  have hnd := c.hr.ip.2.1
  have htr : r[m] ∈ r := List.getElem_mem hm
  have hta : r[m] ≠ a₀ := by rw [← h0]; intro e; have := idx_inj hnd hm hpos e; omega
  have htb : r[m] ≠ b₀ := by rw [← hl]; intro e; have := idx_inj hnd hm (by omega) e; omega
  have hL1 := h.q1LS ha hb htr hta htb htQ
  refine ⟨hL1, ?_⟩
  by_contra hR
  obtain ⟨a, haA, hka⟩ := h.qk_A hR
  have hAc : ∀ a' ∈ A, G.Adj qₖ a' := by
    by_contra hn
    push Not at hn
    obtain ⟨a', ha', hn'⟩ := hn
    obtain ⟨T₁, T₂, a1, b1, a2, b2, hst, h1, h2⟩ :=
      sc_split_A c.hS (fun z => G.Adj qₖ z) haA ha' hka hn'
    exact h2 (h.no_bad_step ha hb hL1 hodd hm hm1 hm2 htQ hmax hst h1)
  have hss : ∀ {T₁ T₂ : List V} {a1 b1 a2 b2 : V}, StepData G A C B T₁ T₂ a1 b1 a2 b2 →
      T₁.length = 2 ∧ r.length = m + 3 ∧
      (∀ q ∈ qs, q ≠ q₁ → G.Adj (r[m + 1]'(by omega)) q) ∧ ¬ G.Adj (r[m + 1]'(by omega)) q₁ :=
    fun hst => h.step_short hb hL1 hodd hm hm1 hm2 htQ hmax hst (hAc _ hst.r1.ha)
  obtain ⟨T₁, T₂, a1, b1, a2, b2, hst0⟩ := sc_some_step c.hS
  obtain ⟨-, hr3, huQ, hu1⟩ := hss hst0
  have hedge : ∀ {T₁ T₂ : List V} {a1 b1 a2 b2 : V}, StepData G A C B T₁ T₂ a1 b1 a2 b2 →
      (∀ x ∈ T₁, x = a1 ∨ x = b1) ∧ G.Adj a1 b1 := by
    intro T₁ T₂ a1 b1 a2 b2 hst
    have h2 := (hss hst).1
    have e0 := head_eq_getElem hst.r1.hd (by omega)
    have el := last_eq_getElem hst.r1.tl (by omega)
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := exists_index hx
      rcases (by omega : i = 0 ∨ i = 1) with e | e
      · subst e; exact Or.inl e0
      · subst e; right; rw [← el]; congr 1; omega
    · rw [← e0, ← el]
      exact (ip_adj_iff hst.r1.ip (by omega) (by omega)).mpr (by omega)
  have hC : C = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨T₁, T₂, a1, b1, a2, b2, hst, hxT⟩ := sc_stepdata_of_mem c.hS (Or.inr hx)
    rcases (hedge hst).1 x hxT with e | e
    · exact Set.disjoint_left.mp (sc_dAC c.hS) (e ▸ hst.r1.ha) hx
    · exact Set.disjoint_left.mp (sc_dBC c.hS) (e ▸ hst.r1.hb) hx
  have hpa : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b := by
    intro a' ha'
    obtain ⟨T₁, T₂, a1, b1, a2, b2, hst, hxT⟩ := sc_stepdata_of_mem c.hS (Or.inl (Or.inl ha'))
    have e := (hst.r1.memA_iff c.hS hxT).mp ha'
    rw [e]
    exact ⟨b1, hst.r1.hb, (hedge hst).2⟩
  have hpb : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b := by
    intro b' hb'
    obtain ⟨T₁, T₂, a1, b1, a2, b2, hst, hxT⟩ := sc_stepdata_of_mem c.hS (Or.inl (Or.inr hb'))
    have e := (hst.r1.memB_iff c.hS hxT).mp hb'
    rw [e]
    exact ⟨a1, hst.r1.ha, (hedge hst).2⟩
  have hb0 : r[m + 2]'(by omega) = b₀ := by rw [← hl]; congr 1; omega
  have hur : r[m + 1]'(by omega) ∈ r := List.getElem_mem _
  have hua : r[m + 1]'(by omega) ≠ a₀ := by
    rw [← h0]; intro e; have := idx_inj hnd (by omega) hpos e; omega
  have hub : r[m + 1]'(by omega) ≠ b₀ := by
    rw [← hb0]; intro e; have := idx_inj hnd (by omega) (by omega) e; omega
  have htu : G.Adj r[m] (r[m + 1]'(by omega)) := (ip_adj_iff c.hr.ip hm (by omega)).mpr (by omega)
  have hbu : G.Adj b₀ (r[m + 1]'(by omega)) := by
    rw [← hb0]; exact (ip_adj_iff c.hr.ip (by omega) (by omega)).mpr (by omega)
  have hbt : ¬ G.Adj b₀ r[m] := by
    rw [← hb0, ip_adj_iff c.hr.ip (by omega) hm]; omega
  have htS : ∀ s ∈ A ∪ B, ¬ G.Adj r[m] s := by
    intro s hs
    exact c.hr.int _ htr hta htb s (by rcases hs with hs | hs <;> simp [hs])
  have huS : ∀ s ∈ A ∪ B, ¬ G.Adj (r[m + 1]'(by omega)) s := by
    intro s hs
    exact c.hr.int _ hur hua hub s (by rcases hs with hs | hs <;> simp [hs])
  have htS' := c.hr.out _ htr
  have huS' := c.hr.out _ hur
  have hsc := compl_sc (G := G) (t := r[m]) (u := r[m + 1]'(by omega)) (sc_dAB c.hS) (sc_Ane c.hS)
    hpa hpb (fun e => htS' (Or.inl (Or.inl e))) (fun e => htS' (Or.inl (Or.inr e)))
    (fun e => huS' (Or.inl (Or.inl e))) (fun e => huS' (Or.inl (Or.inr e))) htu htS huS
  have notin : ∀ x, x ∉ A ∪ B ∪ C → x ≠ r[m] → x ≠ r[m + 1]'(by omega) →
      x ∉ (A ∪ {r[m]}) ∪ (B ∪ {r[m + 1]'(by omega)}) ∪ ∅ := by
    intro x h1 h2 h3 hx
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact h1 (Or.inl (Or.inl hx))
    · exact h2 hx
    · exact h1 (Or.inl (Or.inr hx))
    · exact h3 hx
  have qnot : ∀ x ∈ qs, x ∉ (A ∪ {r[m]}) ∪ (B ∪ {r[m + 1]'(by omega)}) ∪ ∅ := by
    intro x hx
    obtain ⟨h1, h2⟩ := h.out hx
    exact notin x h1 (fun e => h2 (e ▸ htr)) (fun e => h2 (e ▸ hur))
  have hban : IsBanister Gᶜ (A ∪ {r[m]}) ∅ (B ∪ {r[m + 1]'(by omega)}) (b₀ :: qs.reverse) := by
    refine ⟨ip_cons (ip_reverse h.hq) ?_ ?_, ?_, b₀, q₁, rfl, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun e => (h.out (List.mem_reverse.mp e)).2 c.hr.mem_b
    · intro x hx
      have hx' := List.mem_reverse.mp hx
      rw [List.head?_reverse, h.hkq, Option.some.injEq, compl_adj_iff]
      constructor
      · rintro ⟨-, hn⟩
        by_contra hne
        exact hn (h.adj_b0 hx' (Ne.symm hne)).symm
      · intro e
        rw [← e]
        exact ⟨fun e' => (h.out h.qkmem).2 (e' ▸ c.hr.mem_b), fun e' => hb e'.symm⟩
    · intro x hx
      rcases List.mem_cons.mp hx with e | hx'
      · rw [e]; exact notin b₀ (c.hr.out _ c.hr.mem_b) (Ne.symm htb) (Ne.symm hub)
      · exact qnot x (List.mem_reverse.mp hx')
    · rw [List.getLast?_cons, List.getLast?_reverse, h.h1q]; rfl
    · exact notin b₀ (c.hr.out _ c.hr.mem_b) (Ne.symm htb) (Ne.symm hub)
    · rintro x (hx | hx)
      · exact compl_adj_iff.mpr ⟨fun e => c.hr.out _ c.hr.mem_b (e ▸ Or.inl (Or.inl hx)),
          c.hr.rs.2.2 x (Or.inl hx)⟩
      · rw [Set.mem_singleton_iff.mp hx]; exact compl_adj_iff.mpr ⟨Ne.symm htb, hbt⟩
    · rintro x ((hx | hx) | hx) e
      · exact (compl_adj_iff.mp e).2 (c.hr.rs.2.1 x hx)
      · rw [Set.mem_singleton_iff.mp hx] at e; exact (compl_adj_iff.mp e).2 hbu
      · exact hx
    · exact qnot q₁ h.q1mem
    · obtain ⟨h1, h2⟩ := h.out h.q1mem
      rintro x (hx | hx)
      · exact compl_adj_iff.mpr ⟨fun e => h1 (e ▸ Or.inl (Or.inr hx)),
          hL1.2.2 x (Or.inl hx)⟩
      · rw [Set.mem_singleton_iff.mp hx]
        exact compl_adj_iff.mpr ⟨fun e => h2 (e ▸ hur), fun e => hu1 e.symm⟩
    · rintro x ((hx | hx) | hx) e
      · exact (compl_adj_iff.mp e).2 (h.Acomp h.q1mem h.ne x hx)
      · rw [Set.mem_singleton_iff.mp hx] at e; exact (compl_adj_iff.mp e).2 (htQ q₁ h.q1mem).symm
      · exact hx
    · intro x hx hxb hx1 s hs e
      have hx' : x ∈ qs := by
        rcases List.mem_cons.mp hx with e' | hx'
        · exact absurd e' hxb
        · exact List.mem_reverse.mp hx'
      apply (compl_adj_iff.mp e).2
      rcases hs with ((hs | hs) | (hs | hs)) | hs
      · by_cases hxk : x = qₖ
        · rw [hxk]; exact hAc s hs
        · exact h.Acomp hx' hxk s hs
      · rw [Set.mem_singleton_iff.mp hs]; exact (htQ x hx').symm
      · exact h.Bcomp hx' hx1 s hs
      · rw [Set.mem_singleton_iff.mp hs]; exact (huQ x hx' hx1).symm
      · exact absurd hs (Set.notMem_empty s)
  rcases h.sm.2 with hCne | hno
  · rw [hC] at hCne; exact Set.not_nonempty_empty hCne
  apply hno
  refine ⟨A ∪ {r[m]}, ∅, B ∪ {r[m + 1]'(by omega)}, b₀ :: qs.reverse, ⟨hsc, hban, ?_⟩, ?_⟩
  · simp only [List.length_cons, List.length_reverse, Nat.add_sub_cancel]
    obtain ⟨k, hk⟩ := hodd
    have := h.len2
    omega
  · refine ssubset_of_subset_not_subset ?_ ?_
    · intro x hx
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inl (Or.inr (Or.inl hx))
      · rw [hC] at hx; exact absurd hx (Set.notMem_empty x)
    · intro hsub
      exact htS' (hsub (Or.inl (Or.inl (Or.inr rfl))))
end case2b
theorem H5.main [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
    {a₀ b₀ : V} {qs : List V} {q₁ qₖ : V} (h : H5 G A C B r a₀ b₀ qs q₁ qₖ) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qₖ := by
  by_cases ha : G.Adj q₁ a₀ <;> by_cases hb : G.Adj qₖ b₀
  · exact ⟨h.case1 ha hb, leftStar_rev.mp (h.rev.case1 hb ha)⟩
  · exact h.case2 ha hb
  · have := h.rev.case2 hb ha
    exact ⟨rightStar_rev.mp this.2, leftStar_rev.mp this.1⟩
  · exact h.case3 ha hb
theorem main_12_5 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (h2 : ¬ HasTwoBreaker G)
    (A C B : Set V) (r : List V) (a₀ b₀ : V)
    (hK : IsStronglyMaximalStaircase G A C B r)
    (ha₀ : r.head? = some a₀) (hb₀ : r.getLast? = some b₀)
    (qs : List V) (hq : IsInducedPath Gᶜ qs) (q₁ qₖ : V)
    (hq₁ : qs.head? = some q₁) (hqₖ : qs.getLast? = some qₖ)
    (hmid : ∀ (i : ℕ) (x : V), 0 < i → i + 1 < qs.length → qs[i]? = some x →
      IsLeftDiagonal G A C B r b₀ x ∧ IsRightDiagonal G A C B r a₀ x)
    (hfirst : IsLeftDiagonal G A C B r b₀ q₁ ∧ ¬ IsRightDiagonal G A C B r a₀ q₁)
    (hlast : IsRightDiagonal G A C B r a₀ qₖ ∧ ¬ IsLeftDiagonal G A C B r b₀ qₖ) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qₖ := by
  have hr := ban_data hK.1.1.2.1 ha₀ hb₀
  have c : Ctx G A C B r a₀ b₀ := ⟨hG, hK4, hprism, h1, hK.1, hr⟩
  have hne : q₁ ≠ qₖ := by
    intro e; rw [e] at hfirst; exact hlast.2 hfirst.1
  have hpos : 0 < qs.length := List.length_pos_iff.mpr hq.1
  have e0 := head_eq_getElem hq₁ hpos
  have el := last_eq_getElem hqₖ hpos
  have hcase : ∀ x ∈ qs, x = q₁ ∨ x = qₖ ∨
      (IsLeftDiagonal G A C B r b₀ x ∧ IsRightDiagonal G A C B r a₀ x) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := exists_index hx
    by_cases hi0 : i = 0
    · left; subst hi0; exact e0
    by_cases hil : i + 1 = qs.length
    · right; left; rw [← el]; congr 1; omega
    · right; right
      exact hmid i _ (by omega) (by omega) (List.getElem?_eq_getElem hi)
  refine H5.main ⟨c, hK, h2, hq, hq₁, hqₖ, hne, ?_, ?_, hfirst.2, hlast.2⟩
  · intro x hx hxk
    rcases hcase x hx with e | e | e
    · rw [e]; exact hfirst.1
    · exact absurd e hxk
    · exact e.1
  · intro x hx hx1
    rcases hcase x hx with e | e | e
    · exact absurd e hx1
    · rw [e]; exact hlast.1
    · exact e.2
end SPGT.S13D
set_option autoImplicit false
namespace SPGT.S13F
open StrongPerfectGraph.OddPrism SPGT.S13D
variable {V : Type*}
def QC (G : SimpleGraph V) (Q : Set V) (x : V) : Prop := ∀ q ∈ Q, G.Adj x q
theorem getLast_cons_of {l : List V} {x a : V} (h : l.getLast? = some x) :
    (a :: l).getLast? = some x := by
  cases l with
  | nil => simp at h
  | cons b t => rw [List.getLast?_cons_cons]; exact h
theorem mem_seg {l : List V} {i j : ℕ} {x : V} :
    x ∈ (l.take (j + 1)).drop i ↔ ∃ t, ∃ ht : t < l.length, i ≤ t ∧ t ≤ j ∧ l[t] = x := by
  rw [mem_drop_idx]
  constructor
  · rintro ⟨t, ht, hit, rfl⟩
    simp only [List.length_take] at ht
    exact ⟨t, by omega, hit, by omega, by simp [List.getElem_take]⟩
  · rintro ⟨t, ht, hit, htj, rfl⟩
    exact ⟨t, by simp; omega, hit, by simp [List.getElem_take]⟩
theorem l22 [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : IsBerge G) {Q : Set V}
    (hQ : StrongPerfectGraph.Main.IsConnectedSet Gᶜ Q) {P : List V} (hP : IsInducedPath G P)
    (hPQ : ∀ x ∈ P, x ∉ Q) (hodd : Odd (P.length - 1)) {u w : V} (hu : P.head? = some u)
    (hw : P.getLast? = some w) (hcu : QC G Q u) (hcw : QC G Q w) (h3 : 3 ≤ P.length)
    {v : V} (hv : QC G Q v) :
    ∃ p ∈ P, p ≠ u ∧ p ≠ w ∧ (QC G Q p ∨ G.Adj v p) := by
  by_contra hno
  push Not at hno
  have hpos : 0 < P.length := by omega
  have h0 := head_eq_getElem hu hpos
  have hl := last_eq_getElem hw hpos
  have hnd := hP.2.1
  have hce : ¬ SPGT.HasCompleteEdge G Q P := by
    rintro ⟨i, x, y, hx, hy, hcx, hcy⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hy
    by_cases hi0 : i = 0
    · subst hi0
      exact (hno P[1] (List.getElem_mem _)
        (by rw [← h0]; intro e; have := idx_inj hnd hi' hpos e; omega)
        (by rw [← hl]; intro e; have := idx_inj hnd hi' (by omega) e; omega)).1 hcy
    · exact (hno P[i] (List.getElem_mem _)
        (by rw [← h0]; intro e; have := idx_inj hnd hi hpos e; omega)
        (by rw [← hl]; intro e; have := idx_inj hnd hi (by omega) e; omega)).1 hcx
  obtain ⟨p, ⟨i, hi0, hi1, hip⟩, hvp⟩ :=
    SPGT.Tools.lemma_2_2 G hG Q hQ P (ipM hP) hPQ hodd u w hu hw hcu hcw hce v hv
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hip
  exact (hno P[i] (List.getElem_mem _)
    (by rw [← h0]; intro e; have := idx_inj hnd hi hpos e; omega)
    (by rw [← hl]; intro e; have := idx_inj hnd hi (by omega) e; omega)).2 hvp
structure T2 (G : SimpleGraph V) (A C B : Set V) (r : List V) (a₀ b₀ : V) (Q : Set V) :
    Prop where
  c : Ctx G A C B r a₀ b₀
  out : ∀ q ∈ Q, q ∉ A ∪ B ∪ C ∧ q ∉ r
  conn : StrongPerfectGraph.Main.IsConnectedSet Gᶜ Q
  hA : ∃ a ∈ A, QC G Q a
  hB : ∃ b ∈ B, QC G Q b
  na : ¬ QC G Q a₀
  nb : ¬ QC G Q b₀
  hr : ∃ x ∈ r, QC G Q x
section t2
variable {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V} {Q : Set V}
theorem T2.rev (h : T2 G A C B r a₀ b₀ Q) : T2 G B C A r.reverse b₀ a₀ Q := by
  refine ⟨h.c.rev, ?_, h.conn, h.hB, h.hA, h.nb, h.na, ?_⟩
  · intro q hq
    refine ⟨?_, by rw [List.mem_reverse]; exact (h.out q hq).2⟩
    rw [union_rev]; exact (h.out q hq).1
  · obtain ⟨x, hx, hc⟩ := h.hr
    exact ⟨x, List.mem_reverse.mpr hx, hc⟩
theorem T2.notQ (h : T2 G A C B r a₀ b₀ Q) {x : V} (hx : x ∈ r ∨ x ∈ A ∪ B ∪ C) : x ∉ Q := by
  intro hq
  rcases hx with hx | hx
  · exact (h.out x hq).2 hx
  · exact (h.out x hq).1 hx
variable [Fintype V] [DecidableEq V]
theorem T2.first (h : T2 G A C B r a₀ b₀ Q) :
    ∃ m, ∃ hm : m < r.length, QC G Q r[m] ∧
      (∀ j, ∀ hj : j < r.length, j < m → ¬ QC G Q r[j]) ∧ Odd m := by
  have c := h.c
  obtain ⟨x, hx, hcx⟩ := h.hr
  obtain ⟨i, hi, rfl⟩ := exists_index hx
  obtain ⟨m, hm, hcm, hmin⟩ := exists_min_idx r (QC G Q) ⟨i, hi, hcx⟩
  refine ⟨m, hm, hcm, hmin, ?_⟩
  have hpos : 0 < r.length := List.length_pos_iff.mpr c.hr.ip.1
  have h0 := head_eq_getElem c.hr.hd hpos
  have hl := last_eq_getElem c.hr.tl hpos
  have hnd := c.hr.ip.2.1
  have hlen := c.hlen
  have hm0 : m ≠ 0 := by rintro rfl; exact h.na (h0 ▸ hcm)
  have hml : m + 1 < r.length := by
    by_contra hh
    have e : m = r.length - 1 := by omega
    subst e; exact h.nb (hl ▸ hcm)
  rw [← Nat.not_even_iff_odd]
  intro hev
  obtain ⟨a, haA, hca⟩ := h.hA
  obtain ⟨b, hbB, hcb⟩ := h.hB
  have haS : a ∈ A ∪ B ∪ C := Or.inl (Or.inl haA)
  have hbS : b ∈ A ∪ B ∪ C := Or.inl (Or.inr hbB)
  have hmemT : ∀ y ∈ r.take (m + 1), ∃ t, ∃ ht : t < r.length, t ≤ m ∧ r[t] = y := by
    intro y hy; obtain ⟨t, ht, h1, h2⟩ := mem_take_idx.mp hy; exact ⟨t, ht, by omega, h2⟩
  have hip : IsInducedPath G (a :: r.take (m + 1)) := by
    refine ip_cons (ip_take c.hr.ip (by omega)) ?_ ?_
    · intro ha; obtain ⟨t, ht, -, e⟩ := hmemT a ha
      exact c.hr.out _ (List.getElem_mem ht) (e ▸ haS)
    · intro y hy
      rw [head_take (by omega) c.hr.hd, Option.some.injEq]
      obtain ⟨t, ht, htm, rfl⟩ := hmemT y hy
      constructor
      · intro hadj
        by_contra hne
        have hne' : r[t] ≠ a₀ := fun e => hne e.symm
        have hb' : r[t] ≠ b₀ := by
          rw [← hl]; intro e; have := idx_inj hnd ht (by omega) e; omega
        exact c.hr.int _ (List.getElem_mem ht) hne' hb' a haS hadj.symm
      · intro e; rw [← e]; exact (c.hr.ls.2.1 a haA).symm
  have hlenP : (a :: r.take (m + 1)).length = m + 2 := by
    simp only [List.length_cons, List.length_take]; omega
  obtain ⟨p, hp, hpa, hpm, hp'⟩ := l22 c.hG h.conn hip
    (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.notQ (Or.inr haS)
      · exact h.notQ (Or.inl (List.mem_of_mem_take hy)))
    (by rw [hlenP]; simpa using hev.add_one) rfl (getLast_cons_of (last_take hm)) hca hcm
    (by rw [hlenP]; omega) hcb
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hpa rfl
  obtain ⟨t, ht, htm, rfl⟩ := hmemT p hp
  have htm' : t < m := by
    rcases Nat.lt_or_ge t m with h' | h'
    · exact h'
    · exact absurd (by congr 1; omega) hpm
  rcases hp' with hq | hadj
  · exact hmin t ht htm' hq
  · by_cases ht0 : t = 0
    · subst ht0
      exact c.hr.ls.2.2 b (Or.inl hbB) (h0 ▸ hadj.symm)
    · exact c.hr.int _ (List.getElem_mem ht)
        (by rw [← h0]; intro e; have := idx_inj hnd ht hpos e; omega)
        (by rw [← hl]; intro e; have := idx_inj hnd ht (by omega) e; omega) b hbS hadj.symm
theorem T2.last (h : T2 G A C B r a₀ b₀ Q) :
    ∃ m, ∃ hm : m < r.length, QC G Q r[m] ∧
      (∀ j, ∀ hj : j < r.length, m < j → ¬ QC G Q r[j]) ∧ Odd (r.length - 1 - m) := by
  obtain ⟨m, hm, hc, hmin, hodd⟩ := h.rev.first
  rw [List.length_reverse] at hm
  refine ⟨r.length - 1 - m, by omega, ?_, ?_, ?_⟩
  · rw [List.getElem_reverse] at hc; exact hc
  · intro j hj hjm hcj
    apply hmin (r.length - 1 - j) (by simp; omega) (by omega)
    rw [List.getElem_reverse]
    have e : r.length - 1 - (r.length - 1 - j) = j := by omega
    simp only [e]; exact hcj
  · have e : r.length - 1 - (r.length - 1 - m) = m := by omega
    rw [e]; exact hodd
end t2
end SPGT.S13F
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SPGT.S13F
open StrongPerfectGraph.OddPrism SPGT.S13D
variable {V : Type*}
structure S2 (G : SimpleGraph V) (A C B : Set V) (r : List V) (a₀ b₀ : V) (Q : Set V)
    (r₁ r₂ : List V) (a₁ b₁ a₂ b₂ : V) (ms mt : ℕ) : Prop where
  h : T2 G A C B r a₀ b₀ Q
  st : StepData G A C B r₁ r₂ a₁ b₁ a₂ b₂
  c1 : QC G Q a₁
  n2 : ¬ QC G Q a₂
  hms : ms < r.length
  hmt : mt < r.length
  cs : QC G Q r[ms]
  ct : QC G Q r[mt]
  mins : ∀ j, ∀ hj : j < r.length, j < ms → ¬ QC G Q r[j]
  maxt : ∀ j, ∀ hj : j < r.length, mt < j → ¬ QC G Q r[j]
  os : Odd ms
  ot : Odd (r.length - 1 - mt)
  lt : ms < mt
section s2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
  {Q : Set V} {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V} {ms mt : ℕ}
theorem S2.ms1 (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) : 1 ≤ ms := by
  obtain ⟨k, hk⟩ := s.os; omega
theorem S2.mtl (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) : mt + 2 ≤ r.length := by
  obtain ⟨k, hk⟩ := s.ot; have := s.hmt; omega
theorem S2.int (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) {t : ℕ} (ht : t < r.length)
    (h0 : 0 < t) (h1 : t + 1 < r.length) {y : V} (hy : y ∈ A ∪ B ∪ C) : ¬ G.Adj r[t] y := by
  have c := s.h.c
  have hpos : 0 < r.length := by omega
  have hnd := c.hr.ip.2.1
  exact c.hr.int _ (List.getElem_mem ht)
    (by rw [← head_eq_getElem c.hr.hd hpos]; intro e; have := idx_inj hnd ht hpos e; omega)
    (by rw [← last_eq_getElem c.hr.tl hpos]; intro e; have := idx_inj hnd ht (by omega) e; omega)
    y hy
theorem S2.ne_b0 (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) {t : ℕ} (ht : t < r.length)
    (h1 : t + 1 < r.length) : r[t] ≠ b₀ := by
  have c := s.h.c
  have hpos : 0 < r.length := by omega
  rw [← last_eq_getElem c.hr.tl hpos]; intro e; have := idx_inj c.hr.ip.2.1 ht (by omega) e; omega
theorem S2.ne_a0 (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) {t : ℕ} (ht : t < r.length)
    (h0 : 0 < t) : r[t] ≠ a₀ := by
  have c := s.h.c
  have hpos : 0 < r.length := by omega
  rw [← head_eq_getElem c.hr.hd hpos]; intro e; have := idx_inj c.hr.ip.2.1 ht hpos e; omega
theorem S2.a1S (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) : a₁ ∈ A ∪ B ∪ C :=
  Or.inl (Or.inl s.st.r1.ha)
theorem S2.a2S (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) : a₂ ∈ A ∪ B ∪ C :=
  Or.inl (Or.inl s.st.r2.ha)
theorem S2.noR2 (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) : ∀ y ∈ r₂, ¬ QC G Q y := by
  intro y hy hcy
  have c := s.h.c
  have hS := c.hS
  obtain ⟨i, hi, rfl⟩ := exists_index hy
  obtain ⟨p, hp, hcp, hminp⟩ := exists_min_idx r₂ (QC G Q) ⟨i, hi, hcy⟩
  have hpos2 : 0 < r₂.length := by omega
  have h02 := head_eq_getElem s.st.r2.hd hpos2
  have hp0 : p ≠ 0 := by rintro rfl; exact s.n2 (h02 ▸ hcp)
  have hms := s.hms
  have hmtl := s.mtl
  have hlt := s.lt
  have hms1 := s.ms1
  have hnd := c.hr.ip.2.1
  have hmemT : ∀ y ∈ r.take (ms + 1), ∃ t, ∃ ht : t < r.length, t ≤ ms ∧ r[t] = y := by
    intro y hy; obtain ⟨t, ht, h1, h2⟩ := mem_take_idx.mp hy; exact ⟨t, ht, by omega, h2⟩
  have hmemT2 : ∀ y ∈ r₂.take (p + 1), ∃ t, ∃ ht : t < r₂.length, t ≤ p ∧ r₂[t] = y := by
    intro y hy; obtain ⟨t, ht, h1, h2⟩ := mem_take_idx.mp hy; exact ⟨t, ht, by omega, h2⟩
  have nb0 : ∀ x ∈ r.take (ms + 1), x ≠ b₀ := by
    intro x hx; obtain ⟨t, ht, htm, rfl⟩ := hmemT x hx; exact s.ne_b0 ht (by omega)
  have e01 : ∀ x ∈ r.take (ms + 1), G.Adj x a₁ ↔ x = a₀ ∧ a₁ = a₁ := by
    intro x hx
    rw [ban_rung_adj hS c.hr s.st.r1 x (List.mem_of_mem_take hx) a₁ s.st.r1.mem_a]
    have := nb0 x hx; tauto
  have e02 : ∀ x ∈ r.take (ms + 1), ∀ y ∈ r₂.take (p + 1), G.Adj x y ↔ x = a₀ ∧ y = a₂ := by
    intro x hx y hy
    rw [ban_rung_adj hS c.hr s.st.r2 x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy)]
    have := nb0 x hx; tauto
  have e12 : ∀ y ∈ r₂.take (p + 1), G.Adj a₁ y ↔ a₁ = a₁ ∧ y = a₂ := by
    intro y hy
    rw [s.st.adj a₁ s.st.r1.mem_a y (List.mem_of_mem_take hy)]
    have := s.st.r1.ne hS; tauto
  have d01 : ∀ x ∈ r.take (ms + 1), x ≠ a₁ := fun x hx e =>
    ban_rung_disj hS c.hr s.st.r1 x (List.mem_of_mem_take hx) (e ▸ s.st.r1.mem_a)
  have d02 : ∀ x ∈ r.take (ms + 1), x ∉ r₂.take (p + 1) := fun x hx hx' =>
    ban_rung_disj hS c.hr s.st.r2 x (List.mem_of_mem_take hx) (List.mem_of_mem_take hx')
  have d12 : a₁ ∉ r₂.take (p + 1) := fun hx =>
    s.st.disj a₁ s.st.r1.mem_a (List.mem_of_mem_take hx)
  have hl0 : (r.take (ms + 1)).length = ms + 1 := by simp; omega
  have hl2 : (r₂.take (p + 1)).length = p + 1 := by simp; omega
  have := SPGT.Tools.lemma_2_8 G c.hG Q s.h.conn ![a₀, a₁, a₂] ![r[ms], a₁, r₂[p]]
    ![r.take (ms + 1), [a₁], r₂.take (p + 1)]
    (by
      intro i; fin_cases i
      · exact ipM (ip_take c.hr.ip (by omega))
      · exact ipM (ip_single G a₁)
      · exact ipM (ip_take s.st.r2.ip (by omega)))
    (by
      intro i; fin_cases i
      · exact head_take (by omega) c.hr.hd
      · rfl
      · exact head_take (by omega) s.st.r2.hd)
    (by
      intro i; fin_cases i
      · exact last_take hms
      · rfl
      · exact last_take hp)
    (by
      intro i j hij x hx hx'
      fin_cases i <;> fin_cases j <;> simp at hij hx hx'
      · exact d01 x hx hx'
      · exact d02 x hx hx'
      · subst hx; exact d01 _ hx' rfl
      · subst hx; exact d12 hx'
      · exact d02 x hx' hx
      · subst hx'; exact d12 hx)
    (by
      intro i j hij x hx y hy
      fin_cases i <;> fin_cases j <;> simp at hij hx hy ⊢
      · subst hy; simpa using e01 x hx
      · exact e02 x hx y hy
      · subst hx; rw [G.adj_comm]; simpa using e01 y hy
      · subst hx; simpa using e12 y hy
      · rw [G.adj_comm, e02 y hy x hx, and_comm]
      · subst hy; rw [G.adj_comm]; simpa using e12 x hx)
    (by
      intro i x hx
      fin_cases i <;> simp at hx
      · exact s.h.notQ (Or.inl (List.mem_of_mem_take hx))
      · subst hx; exact s.h.notQ (Or.inr s.a1S)
      · exact s.h.notQ (Or.inr (s.st.r2.mem_S hS (List.mem_of_mem_take hx))))
    (by
      intro i x hx
      fin_cases i <;> simp at hx ⊢
      · obtain ⟨t, ht, htm, rfl⟩ := hmemT x hx
        constructor
        · intro hc
          have : t = ms := by
            by_contra hne; exact s.mins t ht (by omega) hc
          subst this; rfl
        · intro e; rw [e]; exact s.cs
      · subst hx; exact ⟨fun _ => rfl, fun _ => s.c1⟩
      · obtain ⟨t, ht, htm, rfl⟩ := hmemT2 x hx
        constructor
        · intro hc
          have : t = p := by
            by_contra hne; exact hminp t ht (by omega) hc
          subst this; rfl
        · intro e; rw [e]; exact hcp)
  have hmt := s.hmt
  have nt : ∀ k : Fin 3, ¬ G.Adj r[mt] (![a₀, a₁, a₂] k) := by
    intro k; fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [← head_eq_getElem c.hr.hd (by omega), ip_adj_iff c.hr.ip hmt (by omega)]; omega
    · exact s.int hmt (by omega) (by omega) s.a1S
    · exact s.int hmt (by omega) (by omega) s.a2S
  rcases this with ⟨i, j, hij, hi1, hj1⟩ | ⟨k, i, j, hij, hik, hjk, hk1, hi2, hj2, hv⟩
  · fin_cases i <;> fin_cases j <;> simp at hij hi1 hj1 <;> omega
  · rcases hv r[mt] s.ct with h' | h'
    · exact nt i h'
    · exact nt j h'
end s2
end SPGT.S13F
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SPGT.S13F
open StrongPerfectGraph.OddPrism SPGT.S13D
variable {V : Type*}
section s2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
  {Q : Set V} {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V} {ms mt : ℕ}
theorem S2.r2odd (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) : Odd (r₂.length - 1) :=
  (banister_rung_odd G s.h.c.hG s.h.c.hprism A C B s.h.c.hS r s.h.c.hban).1 r₂ s.st.r2.isRung
theorem S2.adj (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) (hno : ∀ y ∈ r₂, ¬ QC G Q y) :
    mt = ms + 1 := by
  by_contra hne
  have c := s.h.c
  have hS := c.hS
  have hms := s.hms
  have hmt := s.hmt
  have hmtl := s.mtl
  have hlt := s.lt
  have hms1 := s.ms1
  have hnd := c.hr.ip.2.1
  have hpos : 0 < r.length := by omega
  have hgap : ms + 2 ≤ mt := by omega
  obtain ⟨k, hk, hk1, hk2, hck⟩ : ∃ k, ∃ hk : k < r.length, ms < k ∧ k < mt ∧ QC G Q r[k] := by
    have hip : IsInducedPath G ((r.take (mt + 1)).drop ms) :=
      ip_drop (ip_take c.hr.ip (by omega)) (by simp; omega)
    have hlen : ((r.take (mt + 1)).drop ms).length = mt - ms + 1 := by simp; omega
    obtain ⟨p, hp, hpu, hpw, hp'⟩ := l22 c.hG s.h.conn hip
      (by intro x hx; exact s.h.notQ (Or.inl (List.mem_of_mem_take (List.mem_of_mem_drop hx))))
      (by
        rw [hlen]
        obtain ⟨a, ha⟩ := c.hodd; obtain ⟨b, hb⟩ := s.os; obtain ⟨d, hd⟩ := s.ot
        exact ⟨a - b - d - 1, by omega⟩)
      (by rw [head_drop (by simp; omega)]; simp [List.getElem_take])
      (by
        rw [last_drop (by simp; omega) (last_take hmt)])
      s.cs s.ct (by rw [hlen]; omega) s.c1
    obtain ⟨t, ht, h1, h2, rfl⟩ := mem_seg.mp hp
    have h1' : ms < t := by
      rcases Nat.lt_or_ge ms t with h | h
      · exact h
      · exact absurd (by congr 1; omega) hpu
    have h2' : t < mt := by
      rcases Nat.lt_or_ge t mt with h | h
      · exact h
      · exact absurd (by congr 1; omega) hpw
    rcases hp' with hq | hadj
    · exact ⟨t, ht, h1', h2', hq⟩
    · exact absurd hadj.symm (s.int ht (by omega) (by omega) s.a1S)
  set L1 := (r.take (ms + 1)).reverse with hL1
  set L3 := (r.drop mt).reverse with hL3
  have hmemT : ∀ y ∈ L1, ∃ t, ∃ ht : t < r.length, t ≤ ms ∧ r[t] = y := by
    intro y hy
    obtain ⟨t, ht, h1, h2⟩ := mem_take_idx.mp (List.mem_reverse.mp hy); exact ⟨t, ht, by omega, h2⟩
  have hmemD : ∀ y ∈ L3, ∃ t, ∃ ht : t < r.length, mt ≤ t ∧ r[t] = y := by
    intro y hy; exact mem_drop_idx.mp (List.mem_reverse.mp hy)
  have hL1hd : L1.head? = some r[ms] := by rw [hL1, List.head?_reverse]; exact last_take hms
  have hL1tl : L1.getLast? = some a₀ := by
    rw [hL1, List.getLast?_reverse]; exact head_take (by omega) c.hr.hd
  have hL3hd : L3.head? = some b₀ := by
    rw [hL3, List.head?_reverse]; exact last_drop hmt c.hr.tl
  have hL3tl : L3.getLast? = some r[mt] := by
    rw [hL3, List.getLast?_reverse]; exact head_drop hmt
  have ip1 : IsInducedPath G L1 := ip_reverse (ip_take c.hr.ip (by omega))
  have ip3 : IsInducedPath G L3 := ip_reverse (ip_drop c.hr.ip hmt)
  have ip12 : IsInducedPath G (L1 ++ r₂) := by
    refine ip_append ip1 s.st.r2.ip ?_ ?_
    · intro x hx hx'
      obtain ⟨t, ht, -, rfl⟩ := hmemT x hx
      exact ban_rung_disj hS c.hr s.st.r2 _ (List.getElem_mem ht) hx'
    · intro x hx y hy
      obtain ⟨t, ht, htm, rfl⟩ := hmemT x hx
      rw [hL1tl, s.st.r2.hd, ban_rung_adj hS c.hr s.st.r2 _ (List.getElem_mem ht) y hy,
        Option.some.injEq, Option.some.injEq]
      have := s.ne_b0 ht (by omega)
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1.symm, h2.symm⟩
        · exact absurd h1 this
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1.symm, h2.symm⟩
  have hP : IsInducedPath G (L1 ++ r₂ ++ L3) := by
    refine ip_append ip12 ip3 ?_ ?_
    · intro x hx hx'
      obtain ⟨t', ht', ht'm, rfl⟩ := hmemD x hx'
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨t, ht, htm, e⟩ := hmemT _ hx
        have := idx_inj hnd ht ht' e; omega
      · exact ban_rung_disj hS c.hr s.st.r2 _ (List.getElem_mem ht') hx
    · intro x hx y hy
      obtain ⟨t', ht', ht'm, rfl⟩ := hmemD y hy
      rw [List.getLast?_append, s.st.r2.tl, hL3hd]
      simp only [Option.some_or, Option.some.injEq]
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨t, ht, htm, rfl⟩ := hmemT _ hx
        rw [ip_adj_iff c.hr.ip ht ht']
        constructor
        · intro h; omega
        · rintro ⟨h1, -⟩
          exact absurd (h1 ▸ s.st.r2.mem_b) (ban_rung_disj hS c.hr s.st.r2 _ (List.getElem_mem ht))
      · rw [G.adj_comm, ban_rung_adj hS c.hr s.st.r2 _ (List.getElem_mem ht') x hx]
        have := s.ne_a0 ht' (by omega)
        constructor
        · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
          · exact absurd h1 this
          · exact ⟨h2.symm, h1.symm⟩
        · rintro ⟨h1, h2⟩; exact Or.inr ⟨h2.symm, h1.symm⟩
  have hlenP : (L1 ++ r₂ ++ L3).length = ms + 1 + r₂.length + (r.length - mt) := by
    simp [hL1, hL3]; omega
  have hr2 := s.st.r2.len hS
  obtain ⟨p, hp, hpu, hpw, hp'⟩ := l22 c.hG s.h.conn hP
    (by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨t, ht, -, rfl⟩ := hmemT x hx; exact s.h.notQ (Or.inl (List.getElem_mem ht))
        · exact s.h.notQ (Or.inr (s.st.r2.mem_S hS hx))
      · obtain ⟨t, ht, -, rfl⟩ := hmemD x hx; exact s.h.notQ (Or.inl (List.getElem_mem ht)))
    (by
      rw [hlenP]
      obtain ⟨b, hb⟩ := s.os; obtain ⟨d, hd⟩ := s.ot; obtain ⟨e, he⟩ := s.r2odd
      exact ⟨b + d + e + 2, by omega⟩)
    (by rw [List.head?_append, List.head?_append, hL1hd]; rfl)
    (by rw [List.getLast?_append, hL3tl]; rfl)
    s.cs s.ct (by rw [hlenP]; omega) hck
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨t, ht, htm, rfl⟩ := hmemT p hp
      have htm' : t < ms := by
        rcases Nat.lt_or_ge t ms with h | h
        · exact h
        · exact absurd (by congr 1; omega) hpu
      rcases hp' with hq | hadj
      · exact s.mins t ht htm' hq
      · rw [ip_adj_iff c.hr.ip hk ht] at hadj; omega
    · rcases hp' with hq | hadj
      · exact hno p hp hq
      · exact s.int hk (by omega) (by omega) (s.st.r2.mem_S hS hp) hadj
  · obtain ⟨t, ht, htm, rfl⟩ := hmemD p hp
    have htm' : mt < t := by
      rcases Nat.lt_or_ge mt t with h | h
      · exact h
      · exact absurd (by congr 1; omega) hpw
    rcases hp' with hq | hadj
    · exact s.maxt t ht htm' hq
    · rw [ip_adj_iff c.hr.ip hk ht] at hadj; omega
end s2
end SPGT.S13F
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SPGT.S13F
open StrongPerfectGraph.OddPrism SPGT.S13D
variable {V : Type*}
theorem idx_form {C : List V} (hnd : C.Nodup) {x y : V} (hx : C.head? = some x)
    (hy : C.getLast? = some y) (P : V → Prop) (h : ∀ v ∈ C, P v ↔ v = x ∨ v = y) :
    ∀ i v, C[i]? = some v → (P v ↔ i = 0 ∨ i + 1 = C.length) := by
  intro i v hv
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
  have hpos : 0 < C.length := by omega
  rw [h _ (List.getElem_mem hi), ← head_eq_getElem hx hpos, ← last_eq_getElem hy hpos]
  constructor
  · rintro (e | e)
    · left; exact idx_inj hnd hi hpos e
    · right; have := idx_inj hnd hi (by omega) e; omega
  · rintro (e | e)
    · subst e; left; rfl
    · right; congr 1; omega
section s2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
  {Q : Set V} {r₁ r₂ : List V} {a₁ b₁ a₂ b₂ : V} {ms mt : ℕ}
theorem S2.final (s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt) (hno : ∀ y ∈ r₂, ¬ QC G Q y)
    (hadj : mt = ms + 1) : False := by
  have c := s.h.c
  have hS := c.hS
  have hms := s.hms
  have hmt := s.hmt
  have hmtl := s.mtl
  have hms1 := s.ms1
  have hnd := c.hr.ip.2.1
  have hpos : 0 < r.length := by omega
  have hr2 := s.st.r2.len hS
  have ct := s.ct
  have maxt := s.maxt
  subst hadj
  have hmemT : ∀ y ∈ r.take (ms + 1), ∃ t, ∃ ht : t < r.length, t ≤ ms ∧ r[t] = y := by
    intro y hy; obtain ⟨t, ht, h1, h2⟩ := mem_take_idx.mp hy; exact ⟨t, ht, by omega, h2⟩
  have hmemD : ∀ y ∈ r.drop (ms + 1), ∃ t, ∃ ht : t < r.length, ms + 1 ≤ t ∧ r[t] = y :=
    fun y hy => mem_drop_idx.mp hy
  have nr2 : ∀ x ∈ r₂, x ∉ r := fun x hx hx' => ban_rung_disj hS c.hr s.st.r2 x hx' hx
  have ip1 : IsInducedPath G (r.drop (ms + 1) ++ r₂.reverse) := by
    refine ip_append (ip_drop c.hr.ip hmt) (ip_reverse s.st.r2.ip) ?_ ?_
    · intro x hx hx'; exact nr2 x (List.mem_reverse.mp hx') (List.mem_of_mem_drop hx)
    · intro x hx y hy
      obtain ⟨t, ht, htm, rfl⟩ := hmemD x hx
      rw [last_drop hmt c.hr.tl, List.head?_reverse, s.st.r2.tl, Option.some.injEq,
        Option.some.injEq, ban_rung_adj hS c.hr s.st.r2 _ (List.getElem_mem ht) y
          (List.mem_reverse.mp hy)]
      have := s.ne_a0 ht (by omega)
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
        · exact absurd h1 this
        · exact ⟨h1.symm, h2.symm⟩
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨h1.symm, h2.symm⟩
  have hl1hd : (r.drop (ms + 1) ++ r₂.reverse).head? = some r[ms + 1] := by
    rw [List.head?_append, head_drop hmt]; rfl
  have hl1tl : (r.drop (ms + 1) ++ r₂.reverse).getLast? = some a₂ := by
    rw [List.getLast?_append, List.getLast?_reverse, s.st.r2.hd]; rfl
  have hl2hd : (r.take (ms + 1)).head? = some a₀ := head_take (by omega) c.hr.hd
  have hl2tl : (r.take (ms + 1)).getLast? = some r[ms] := last_take hms
  have hole := hole_append ip1 (ip_take c.hr.ip (by omega : 0 < ms + 1))
    (by
      intro x hx hx'
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨t, ht, htm, rfl⟩ := hmemD x hx
        obtain ⟨t', ht', ht'm, e⟩ := hmemT _ hx'
        have := idx_inj hnd ht' ht e; omega
      · exact nr2 x (List.mem_reverse.mp hx) (List.mem_of_mem_take hx'))
    (by
      intro x hx y hy
      obtain ⟨t', ht', ht'm, rfl⟩ := hmemT y hy
      rw [hl1tl, hl2hd, hl1hd, hl2tl]
      simp only [Option.some.injEq]
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨t, ht, htm, rfl⟩ := hmemD x hx
        rw [ip_adj_iff c.hr.ip ht ht']
        have ha2 : a₂ ≠ r[t] := fun e => nr2 a₂ s.st.r2.mem_a (e ▸ List.getElem_mem ht)
        rw [idx_eq_iff hnd hmt ht rfl, idx_eq_iff hnd hms ht' rfl]
        constructor
        · intro h; right; omega
        · rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
          · exact absurd h1 ha2
          · omega
      · have hx' := List.mem_reverse.mp hx
        rw [G.adj_comm, ban_rung_adj hS c.hr s.st.r2 _ (List.getElem_mem ht') x hx']
        have hb := s.ne_b0 ht' (by omega)
        have hxr : r[ms + 1] ≠ x := fun e => nr2 x hx' (e ▸ List.getElem_mem hmt)
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
          · exact Or.inl ⟨h2.symm, h1.symm⟩
          · exact absurd h1 hb
        · rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
          · exact Or.inl ⟨h2.symm, h1.symm⟩
          · exact absurd h1 hxr)
    (by simp; omega)
  set Cl := r.drop (ms + 1) ++ r₂.reverse ++ r.take (ms + 1) with hCl
  have hCnd : Cl.Nodup := hole.2.1
  have hCl_len : Cl.length = (r.length - (ms + 1)) + r₂.length + (ms + 1) := by
    simp [hCl]; omega
  have hChd : Cl.head? = some r[ms + 1] := by rw [hCl, List.head?_append, hl1hd]; rfl
  have hCtl : Cl.getLast? = some r[ms] := by rw [hCl, List.getLast?_append, hl2tl]; rfl
  have hC1 : Cl[1]? = some r[ms + 2] := by
    rw [hCl, List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_drop]
    simp
  have hcomp : ∀ v ∈ Cl, QC G Q v ↔ v = r[ms + 1] ∨ v = r[ms] := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨t, ht, htm, rfl⟩ := hmemD v hv
        rw [idx_eq_iff hnd ht hmt rfl, idx_eq_iff hnd ht hms rfl]
        constructor
        · intro hq; left; by_contra hne; exact maxt t ht (by omega) hq
        · rintro (e | e)
          · subst e; exact ct
          · omega
      · have hv' := List.mem_reverse.mp hv
        constructor
        · intro hq; exact absurd hq (hno v hv')
        · rintro (e | e) <;> exact absurd (e ▸ List.getElem_mem _) (nr2 v hv')
    · obtain ⟨t, ht, htm, rfl⟩ := hmemT v hv
      rw [idx_eq_iff hnd ht hmt rfl, idx_eq_iff hnd ht hms rfl]
      constructor
      · intro hq; right; by_contra hne; exact s.mins t ht (by omega) hq
      · rintro (e | e)
        · omega
        · subst e; exact s.cs
  have h210 := SPGT.Tools.lemma_2_10 G c.hG Q s.h.conn Cl hole (by rw [hCl_len]; omega)
    (by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · exact s.h.notQ (Or.inl (List.mem_of_mem_drop hv))
        · exact s.h.notQ (Or.inr (s.st.r2.mem_S hS (List.mem_reverse.mp hv)))
      · exact s.h.notQ (Or.inl (List.mem_of_mem_take hv)))
    (idx_form hCnd hChd hCtl (QC G Q) hcomp)
  obtain ⟨q, hqQ, hq⟩ : ∃ q ∈ Q, ∀ i v, Cl[i]? = some v → G.Adj q v →
      i = 0 ∨ i = 1 ∨ i + 1 = Cl.length := by
    rcases h210 with ⟨x, hx, hxc⟩ | ⟨a, ha, b, -, hl⟩
    · refine ⟨x, hx, fun i v hv hadj => ?_⟩
      rcases (hxc i v hv).mp hadj with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · exact ⟨a, ha, fun i v hv hadj => (hl.2.1 i v hv).mp hadj⟩
  have hqR2 : ∀ z ∈ r₂, ¬ G.Adj q z := by
    intro z hz hqz
    have hzC : z ∈ Cl := List.mem_append_left _ (List.mem_append_right _ (List.mem_reverse.mpr hz))
    obtain ⟨i, hi, e⟩ := exists_index hzC
    have hiv : Cl[i]? = some z := by rw [List.getElem?_eq_getElem hi, e]
    rcases hq i z hiv hqz with h | h | h
    · subst h
      rw [List.head?_eq_getElem?, hiv, Option.some.injEq] at hChd
      exact nr2 z hz (hChd ▸ List.getElem_mem _)
    · subst h
      rw [hC1, Option.some.injEq] at hiv
      exact nr2 z hz (hiv ▸ List.getElem_mem _)
    · rw [List.getLast?_eq_getElem?, show Cl.length - 1 = i by omega, hiv, Option.some.injEq] at hCtl
      exact nr2 z hz (hCtl ▸ List.getElem_mem _)
  have hsr : r[ms] ∈ r := List.getElem_mem hms
  have hsS : ∀ y ∈ A ∪ B ∪ C, r[ms] ≠ y := fun y hy e => c.hr.out _ hsr (e ▸ hy)
  have := c.single s.st (s.h.out q hqQ).1 (s.h.out q hqQ).2 (i := 0) (j := 1) (by decide)
    (x := r[ms]) (y := a₁) hsr s.st.r1.mem_a (s.cs q hqQ).symm (s.c1 q hqQ).symm
    (Or.inl (not_mem_range3 (s.ne_a0 hms (by omega)) (hsS _ s.a1S) (hsS _ s.a2S)))
    (Or.inl (not_mem_range3 (s.ne_b0 hms (by omega)) (hsS _ (Or.inl (Or.inr s.st.r1.hb)))
      (hsS _ (Or.inl (Or.inr s.st.r2.hb)))))
  obtain ⟨z, hz, hqz⟩ := this 2
  exact hqR2 z hz hqz
end s2
end SPGT.S13F
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SPGT.S13F
open StrongPerfectGraph.OddPrism SPGT.S13D
variable {V : Type*}
section t2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ : V}
  {Q : Set V}
theorem T2.allA (h : T2 G A C B r a₀ b₀ Q) : ∀ a ∈ A, QC G Q a := by
  by_contra hno
  push Not at hno
  obtain ⟨a', ha', hna'⟩ := hno
  obtain ⟨aq, haq, hcaq⟩ := h.hA
  obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hst, hc1, hn2⟩ := sc_split_A h.c.hS (QC G Q) haq ha' hcaq hna'
  obtain ⟨ms, hms, cs, mins, os⟩ := h.first
  obtain ⟨mt, hmt, ct, maxt, ot⟩ := h.last
  have hle : ms ≤ mt := by
    by_contra hlt; exact mins mt hmt (by omega) ct
  have hne : ms ≠ mt := by
    rintro rfl
    obtain ⟨a, ha⟩ := h.c.hodd; obtain ⟨b, hb⟩ := os; obtain ⟨d, hd⟩ := ot; omega
  have s : S2 G A C B r a₀ b₀ Q r₁ r₂ a₁ b₁ a₂ b₂ ms mt :=
    ⟨h, hst, hc1, hn2, hms, hmt, cs, ct, mins, maxt, os, ot, by omega⟩
  exact s.final s.noR2 (s.adj s.noR2)
theorem T2.allAB (h : T2 G A C B r a₀ b₀ Q) : ∀ x ∈ A ∪ B, QC G Q x := by
  rintro x (hx | hx)
  · exact h.allA x hx
  · exact h.rev.allA x hx
end t2
theorem T2.of_breaker [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : StrongPerfectGraph.OddPrism.IsBerge G)
    (hK4 : ¬ AppearsIn K4 G) (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    {A C B : Set V} {r : List V} {Q : Set V} (hQ : IsTwoBreaker G A C B r Q) :
    ∃ a₀ b₀, T2 G A C B r a₀ b₀ Q := by
  obtain ⟨hSM, hQout, hQconn, hA, hB, ⟨a₀, b₀, ha₀, hb₀, ⟨qa, hqa, hqa'⟩, ⟨qb, hqb, hqb'⟩⟩, hr⟩ :=
    hQ
  refine ⟨a₀, b₀, ⟨⟨hG, hK4, hprism, h1, hSM.1, ban_data hSM.1.1.2.1 ha₀ hb₀⟩, hQout, hQconn,
    hA, hB, fun h => hqa' (h qa hqa), fun h => hqb' (h qb hqb), hr⟩⟩
theorem claim2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : StrongPerfectGraph.OddPrism.IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (Q : Set V) (hQ : IsTwoBreaker G A C B r Q) :
    ∀ x ∈ A ∪ B, ∀ q ∈ Q, G.Adj x q := by
  obtain ⟨a₀, b₀, h⟩ := T2.of_breaker hG hK4 hprism h1 hQ
  exact h.allAB
end SPGT.S13F
open StrongPerfectGraph.OddPrism
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (Q : Set V) (hQ : IsTwoBreaker G A C B r Q) :
    ∀ x ∈ A ∪ B, ∀ q ∈ Q, G.Adj x q :=
  SPGT.S13F.claim2 G hG hK4 hprism h1 A C B r Q hQ
