-- Prove2me | solution 1 for SPGT.S13F.claim_12_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:44:13.615315+00:00
-- url     : https://prove2.me/submissions/4bf67df5-e11a-4580-bf72-3d35d94fde7d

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
import Theorems.hex_8b.hex_e4.Thm_SPGT_Tools_lemma_2_1
import Theorems.hex_48.hex_a8.Thm_SPGT_Tools_lemma_2_2
import Theorems.hex_c8.hex_b5.Thm_SPGT_S13F_claim_12_4_2
import Theorems.hex_b5.hex_1d.Thm_SPGT_S13F_claim_12_4_3
import Theorems.hex_da.hex_1b.Thm_SPGT_S13F_claim_12_4_4
import Theorems.hex_9a.hex_25.Thm_StrongPerfectGraph_OddPrism_connected_set_major_or_banister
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
set_option linter.unusedSectionVars false
namespace SPGT.S13G
open StrongPerfectGraph.OddPrism SPGT.S13D
variable {V : Type*}
def QC (G : SimpleGraph V) (Q : Set V) (x : V) : Prop := ∀ q ∈ Q, G.Adj x q
theorem conn_insert {H : SimpleGraph V} {Y : Set V}
    (hY : StrongPerfectGraph.Main.IsConnectedSet H Y) {y0 v : V}
    (hy0 : y0 ∈ Y) (hadj : H.Adj v y0) : StrongPerfectGraph.Main.IsConnectedSet H (insert v Y) := by
  have hsub : Y ⊆ insert v Y := Set.subset_insert v Y
  let f : H.induce Y →g H.induce (insert v Y) :=
    { toFun := fun x => ⟨x.1, hsub x.2⟩
      map_rel' := fun h => h }
  have hv : ∀ a (ha : a ∈ Y), (H.induce (insert v Y)).Reachable ⟨v, Set.mem_insert v Y⟩
      ⟨a, hsub ha⟩ := by
    intro a ha
    have h1 : (H.induce (insert v Y)).Adj ⟨v, Set.mem_insert v Y⟩ ⟨y0, hsub hy0⟩ := hadj
    exact h1.reachable.trans ((hY y0 hy0 a ha).map f)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with rfl | ha'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · rfl
    · exact hv b hb'
  · rcases Set.mem_insert_iff.mp hb with rfl | hb'
    · exact (hv a ha').symm
    · exact (hY a ha' b hb').map f
section strip
variable {G : SimpleGraph V} {A C B : Set V}
theorem nonadj_A (hS : IsStepConnected G A C B) {b : V} (hb : b ∈ B) :
    ∃ a ∈ A, ¬ G.Adj a b := by
  obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hd, hbr⟩ := sc_stepdata_of_mem hS (Or.inl (Or.inr hb))
  have e : b = b₁ := (hd.r1.memB_iff hS hbr).mp hb
  subst e
  refine ⟨a₂, hd.r2.ha, fun h => ?_⟩
  have := (hd.adj b hd.r1.mem_b a₂ hd.r2.mem_a).mp h.symm
  rcases this with ⟨e1, -⟩ | ⟨-, e2⟩
  · exact hd.r1.ne hS e1.symm
  · exact hd.r2.ne hS e2
theorem nonadj_B (hS : IsStepConnected G A C B) {a : V} (ha : a ∈ A) :
    ∃ b ∈ B, ¬ G.Adj a b := by
  obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hd, har⟩ := sc_stepdata_of_mem hS (Or.inl (Or.inl ha))
  have e : a = a₁ := (hd.r1.memA_iff hS har).mp ha
  subst e
  refine ⟨b₂, hd.r2.hb, fun h => ?_⟩
  have := (hd.adj a hd.r1.mem_a b₂ hd.r2.mem_b).mp h
  rcases this with ⟨-, e2⟩ | ⟨e1, -⟩
  · exact hd.r2.ne hS e2.symm
  · exact hd.r1.ne hS e1
end strip
end SPGT.S13G
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SPGT.S13G
open StrongPerfectGraph.OddPrism SPGT.S13D
variable {V : Type*}
theorem frame_get {r : List V} {a b : V} {k : ℕ} (hk : k < r.length) :
    (a :: (r ++ [b]))[k + 1]? = some r[k] := by
  rw [List.getElem?_cons_succ, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
theorem frame_mem {r : List V} {a b x : V} {j : ℕ} (h : (a :: (r ++ [b]))[j]? = some x)
    (h1 : 1 ≤ j) (h2 : j ≤ r.length) : x ∈ r := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [frame_get (by omega)] at h
  rw [← Option.some_inj.mp h]; exact List.getElem_mem _
theorem frame_len (r : List V) (a b : V) : (a :: (r ++ [b])).length = r.length + 2 := by
  simp
theorem frame_last (r : List V) (a b : V) : (a :: (r ++ [b])).getLast? = some b := by
  rw [← List.cons_append, List.getLast?_append]; simp
theorem frame_ip {G : SimpleGraph V} {A C B : Set V} {r : List V} {a₀ b₀ a b : V}
    (hS : IsStepConnected G A C B) (hr : BanData G A C B r a₀ b₀) (ha : a ∈ A) (hb : b ∈ B)
    (hab : ¬ G.Adj a b) : IsInducedPath G (a :: (r ++ [b])) := by
  have hbr : b ∉ r := fun h => hr.out b h (Or.inl (Or.inr hb))
  have h1 : IsInducedPath G (r ++ [b]) := by
    refine ip_append_single hr.ip hbr ?_
    intro x hx
    rw [hr.tl, Option.some_inj]
    constructor
    · intro h
      by_contra hxb
      by_cases hxa : x = a₀
      · subst hxa; exact hr.ls.2.2 b (Or.inl hb) h
      · exact hr.int x hx hxa (fun e => hxb e.symm) b (Or.inl (Or.inr hb)) h
    · rintro rfl; exact hr.rs.2.1 b hb
  refine ip_cons h1 ?_ ?_
  · simp only [List.mem_append, List.mem_singleton, not_or]
    refine ⟨fun h => hr.out a h (Or.inl (Or.inl ha)), ?_⟩
    rintro rfl
    exact Set.disjoint_left.mp (sc_dAB hS) ha hb
  · intro x hx
    have hh : (r ++ [b]).head? = some a₀ := by simp [List.head?_append, hr.hd]
    rw [hh, Option.some_inj]
    rcases List.mem_append.mp hx with hx | hx
    · constructor
      · intro h; by_contra hxa
        by_cases hxb : x = b₀
        · subst hxb; exact hr.rs.2.2 a (Or.inl ha) h.symm
        · exact hr.int x hx (fun e => hxa e.symm) hxb a (Or.inl (Or.inl ha)) h.symm
      · rintro rfl; exact (hr.ls.2.1 a ha).symm
    · simp only [List.mem_singleton] at hx
      subst hx
      constructor
      · intro h; exact absurd h hab
      · intro e; subst e; exact absurd (Or.inl (Or.inr hb)) hr.ls.1
end SPGT.S13G
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SPGT.S13G
open StrongPerfectGraph.OddPrism SPGT.S13D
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
theorem chain_seg_connected {G : SimpleGraph V} {P : List V} (hc : P.IsChain G.Adj) {j : ℕ}
    (hj : j < P.length) :
    StrongPerfectGraph.Main.IsConnectedSet G {z | ∃ i, ∃ hi : i < P.length, i ≤ j ∧ P[i] = z} := by
  have hmem : ∀ i (hi : i < P.length), i ≤ j →
      P[i] ∈ {z | ∃ i, ∃ hi : i < P.length, i ≤ j ∧ P[i] = z} :=
    fun i hi hij => ⟨i, hi, hij, rfl⟩
  have key : ∀ i (hi : i < P.length) (hij : i ≤ j),
      (G.induce {z | ∃ i, ∃ hi : i < P.length, i ≤ j ∧ P[i] = z}).Reachable
        ⟨P[0], hmem 0 (by omega) (by omega)⟩ ⟨P[i], hmem i hi hij⟩ := by
    intro i
    induction i with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro hi hij
      refine (ih (by omega) (by omega)).trans ?_
      apply SimpleGraph.Adj.reachable
      exact List.IsChain.getElem hc n hi
  intro u hu w hw
  obtain ⟨i, hi, hij, rfl⟩ := hu
  obtain ⟨i', hi', hij', rfl⟩ := hw
  exact (key i hi hij).symm.trans (key i' hi' hij')
section c5
variable {G : SimpleGraph V} {A C B : Set V}
theorem nonadj_A_of_C (hS : IsStepConnected G A C B) {x : V} (hx : x ∈ C) :
    ∃ a ∈ A, ¬ G.Adj x a := by
  obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hd, hxr⟩ := sc_stepdata_of_mem hS (Or.inr hx)
  refine ⟨a₂, hd.r2.ha, fun h => ?_⟩
  rcases (hd.adj x hxr a₂ hd.r2.mem_a).mp h with ⟨e1, -⟩ | ⟨e1, -⟩
  · subst e1; exact Set.disjoint_left.mp (sc_dAC hS) hd.r1.ha hx
  · subst e1; exact Set.disjoint_left.mp (sc_dBC hS) hd.r1.hb hx
theorem acomp_leftstar [Fintype V] [DecidableEq V] {r : List V} {a₀ b₀ : V} {Q : Set V}
    (c : Ctx G A C B r a₀ b₀) (h3 : ∀ v, IsMajor G A C B r v → v ∈ Q ∨ QC G Q v) {z : V}
    (hzS : z ∉ A ∪ B ∪ C) (hzQ : z ∉ Q) (hzc : ¬ QC G Q z) (hzA : ∀ a ∈ A, G.Adj z a) :
    IsLeftStar G A C B z := by
  obtain ⟨a, ha⟩ := sc_Ane c.hS
  by_cases hzr : z ∈ r
  · by_cases hz0 : z = a₀
    · subst hz0; exact c.hr.ls
    by_cases hzb : z = b₀
    · subst hzb; exact absurd (hzA a ha) (c.hr.rs.2.2 a (Or.inl ha))
    exact absurd (hzA a ha) (c.hr.int z hzr hz0 hzb a (Or.inl (Or.inl ha)))
  · rcases W_all c hzS hzr with ⟨-, hL, -⟩ | ⟨hM, -⟩ | hst
    · rcases hL with hL | hL
      · exact hL
      · exact absurd hzA hL
    · rcases h3 z hM with h | h
      · exact absurd h hzQ
      · exact absurd h hzc
    · rcases hst with ⟨hL, -⟩ | ⟨hR, -⟩
      · exact hL
      · exact absurd (hzA a ha) (hR.2.2 a (Or.inl ha))
end c5
end SPGT.S13G
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace SPGT.S13G
open StrongPerfectGraph.OddPrism SPGT.S13D
variable {V : Type*}
theorem c5_core [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A C B : Set V} {r : List V}
    {a₀ b₀ : V} {Q : Set V} (c : Ctx G A C B r a₀ b₀)
    (hQout : ∀ q ∈ Q, q ∉ A ∪ B ∪ C ∧ q ∉ r)
    (hQconn : StrongPerfectGraph.Main.IsConnectedSet Gᶜ Q) (hAB : ∀ x ∈ A ∪ B, QC G Q x)
    (h4 : ∀ u v, G.Adj u v → u ∉ Q → v ∉ Q → IsLeftStar G A C B u → IsRightStar G A C B v →
      QC G Q u ∨ QC G Q v)
    {R : List V} {p1 pk : V} (hR : BanData G A C B R p1 pk)
    (hRQ : ∀ z ∈ R, z ∉ Q ∧ ¬ QC G Q z) : False := by
  have hS := c.hS
  have hK := c.hK
  have hne : p1 ≠ pk := hR.ne hS
  have hR2 : 2 ≤ R.length := len_two_of_ne hR.hd hR.tl hne
  have hpos : 0 < R.length := by omega
  have h0 := head_eq_getElem hR.hd hpos
  have hl := last_eq_getElem hR.tl hpos
  have hnd := hR.ip.2.1
  have hR3 : R.length ≠ 2 := by
    intro e
    have hadj : G.Adj R[0] R[1] := (ip_adj_iff hR.ip (by omega) (by omega)).mpr (Or.inl rfl)
    have e1 : R[1] = pk := by rw [← hl]; congr 1; omega
    rw [h0, e1] at hadj
    rcases h4 p1 pk hadj (hRQ p1 hR.mem_a).1 (hRQ pk hR.mem_b).1 hR.ls hR.rs with h | h
    · exact (hRQ p1 hR.mem_a).2 h
    · exact (hRQ pk hR.mem_b).2 h
  obtain ⟨r₁, r₂, a₁, b₁, a₂, b₂, hd⟩ := sc_some_step hS
  have hev : Even (R.length + r₁.reverse.length) := by
    refine cycle_even c.hG hR.ip (ip_reverse hd.r1.ip) ?_ hR.hd hR.tl
      (by rw [List.head?_reverse]; exact hd.r1.tl) (by rw [List.getLast?_reverse]; exact hd.r1.hd)
      ?_ (by simp; have := hd.r1.len hS; omega)
    · intro x hx hx'
      exact hR.out x hx (hd.r1.mem_S hS (List.mem_reverse.mp hx'))
    · intro x hx y hy
      have hy' := List.mem_reverse.mp hy
      have hyS := hd.r1.mem_S hS hy'
      by_cases hx1 : x = p1
      · subst hx1
        rw [hR.a_adj hyS, hd.r1.memA_iff hS hy']
        constructor
        · intro e; exact Or.inr ⟨rfl, e⟩
        · rintro (⟨e, -⟩ | ⟨-, e⟩)
          · exact absurd e hne
          · exact e
      by_cases hxk : x = pk
      · subst hxk
        rw [hR.b_adj hyS, hd.r1.memB_iff hS hy']
        constructor
        · intro e; exact Or.inl ⟨rfl, e⟩
        · rintro (⟨-, e⟩ | ⟨e, -⟩)
          · exact e
          · exact absurd e hx1
      · constructor
        · intro e; exact absurd e (hR.int x hx hx1 hxk y hyS)
        · rintro (⟨e, -⟩ | ⟨e, -⟩)
          · exact absurd e hxk
          · exact absurd e hx1
  have hr1o := (banister_rung_odd G c.hG c.hprism A C B hS r c.hban).1 r₁ hd.r1.isRung
  have hr1l := hd.r1.len hS
  rw [List.length_reverse] at hev
  have hRe : Even R.length := by
    obtain ⟨m, hm⟩ := hr1o; obtain ⟨n, hn⟩ := hev; exact ⟨n - m - 1, by omega⟩
  have hR4 : 4 ≤ R.length := by obtain ⟨m, hm⟩ := hRe; omega
  have hn12 : ¬ G.Adj a₁ b₂ := by
    intro h
    rcases (hd.adj a₁ hd.r1.mem_a b₂ hd.r2.mem_b).mp h with ⟨-, e⟩ | ⟨e, -⟩
    · exact hd.r2.ne hS e.symm
    · exact hd.r1.ne hS e
  have ha₁ := hd.r1.ha
  have hb₂ := hd.r2.hb
  have hP := frame_ip hS hR ha₁ hb₂ hn12
  have hPlen := frame_len R a₁ b₂
  have hodd : Odd ((a₁ :: (R ++ [b₂])).length - 1) := by
    rw [hPlen, show R.length + 2 - 1 = R.length + 1 by omega]; exact hRe.add_one
  have hPX : ∀ x ∈ a₁ :: (R ++ [b₂]), x ∉ Q := by
    intro x hx hxQ
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact (hQout x hxQ).1 (Or.inl (Or.inl ha₁))
    · exact (hRQ x hx).1 hxQ
    · exact (hQout x hxQ).1 (Or.inl (Or.inr hb₂))
  rcases SPGT.Tools.lemma_2_1 G c.hG Q hQconn _ (ipM hP) hPX hodd a₁ b₂ rfl
      (frame_last R a₁ b₂) (hAB a₁ (Or.inl ha₁)) (hAB b₂ (Or.inr hb₂)) with
    ⟨i, x, y, hx, hy, hcx, hcy⟩ | ⟨-, a, haQ, b, hbQ, hleap⟩ | ⟨h4', -⟩
  · have hyl := (List.getElem?_eq_some_iff.mp hy).1
    rw [hPlen] at hyl
    by_cases hi0 : i = 0
    · subst hi0
      exact (hRQ y (frame_mem hy le_rfl (by omega))).2 hcy
    · exact (hRQ x (frame_mem hx (by omega) (by omega))).2 hcx
  · have la := hleap.2.1
    have lb := hleap.2.2
    rw [hPlen] at la lb
    have hi1 : (a₁ :: (R ++ [b₂]))[0 + 1]? = some p1 := by rw [frame_get hpos, h0]
    have hik : (a₁ :: (R ++ [b₂]))[(R.length - 1) + 1]? = some pk := by
      rw [frame_get (by omega), hl]
    have hab : a ≠ b := by
      rintro rfl
      have := (lb _ _ hi1).mp ((la _ _ hi1).mpr (Or.inr (Or.inl rfl)))
      omega
    have haS := (hQout a haQ).1
    have hbS := (hQout b hbQ).1
    have hsc := sc_ext2 hS haS hbS hab ha₁ hb₂ (hAB b₂ (Or.inr hb₂) a haQ).symm
      (hAB a₁ (Or.inl ha₁) b hbQ) (hAB a₁ (Or.inl ha₁) a haQ).symm (hAB b₂ (Or.inr hb₂) b hbQ).symm
      hleap.1 hn12
    have hban := ban_extend hR {a} {b} ∅
      (by
        intro x hx hx'
        simp only [Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at hx'
        rcases hx' with rfl | rfl
        · exact (hRQ x hx).1 haQ
        · exact (hRQ x hx).1 hbQ)
      (by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]
        exact ((la _ _ hi1).mpr (Or.inr (Or.inl rfl))).symm)
      (by
        intro x hx e
        simp only [Set.union_empty, Set.mem_singleton_iff] at hx
        subst hx
        have := (lb _ _ hi1).mp e.symm; omega)
      (by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]
        exact ((lb _ _ hik).mpr (Or.inr (Or.inl (by omega)))).symm)
      (by
        intro x hx e
        simp only [Set.union_empty, Set.mem_singleton_iff] at hx
        subst hx
        have := (la _ _ hik).mp e.symm; omega)
      (by
        intro x hx hx1 hxk s hs e
        obtain ⟨t, ht, rfl⟩ := exists_index hx
        have ht0 : t ≠ 0 := by rintro rfl; exact hx1 h0
        have htk : t ≠ R.length - 1 := by rintro rfl; exact hxk hl
        have hit : (a₁ :: (R ++ [b₂]))[t + 1]? = some R[t] := frame_get ht
        simp only [Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · have := (la _ _ hit).mp e.symm; omega
        · have := (lb _ _ hit).mp e.symm; omega)
    apply hK.2
    refine ⟨A ∪ {a}, C ∪ ∅, B ∪ {b}, R, ⟨hsc, hban.isBanister, by omega⟩,
      Set.subset_union_left, Set.subset_union_left, Set.subset_union_left, ?_⟩
    rw [Set.ssubset_def]
    refine ⟨fun x hx => ?_, fun hsub => haS (hsub (by simp))⟩
    simp only [Set.mem_union] at hx ⊢; tauto
  · rw [hPlen] at h4'; omega
end SPGT.S13G
set_option autoImplicit false
namespace SPGT.S13G
open StrongPerfectGraph.OddPrism SPGT.S13D
theorem claim5 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : StrongPerfectGraph.OddPrism.IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ StrongPerfectGraph.OddPrism.ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    {A C B : Set V} {r : List V} {Q : Set V} (hQ : IsTwoBreaker G A C B r Q)
    (hmax : ∀ Q' : Set V, IsTwoBreaker G A C B r Q' → Q ⊆ Q' → Q' ⊆ Q) :
    ∀ P : List V, P.IsChain G.Adj → ∀ x y : V, P.head? = some x → P.getLast? = some y →
      (∀ a ∈ A, G.Adj x a) → (∃ s ∈ B ∪ C, G.Adj y s) →
      ∃ z ∈ P, z ∈ Q ∨ ∀ q ∈ Q, G.Adj z q := by
  intro P hc x y hx hy hxA hyBC
  by_contra hno
  push Not at hno
  have hno' : ∀ z ∈ P, z ∉ Q ∧ ¬ QC G Q z := by
    intro z hz
    obtain ⟨h1, q, hq, h2⟩ := hno z hz
    exact ⟨h1, fun h => h2 (h q hq)⟩
  have hAB := SPGT.S13F.claim_12_4_2 G hG hK4 hprism h1 A C B r Q hQ
  have h3 := SPGT.S13F.claim_12_4_3 G hG hK4 hprism h1 A C B r Q hQ hmax
  have h4 := SPGT.S13F.claim_12_4_4 G hG hK4 hprism h1 A C B r Q hQ
  obtain ⟨hSM, hQout, hQconn, -, -, ⟨a₀, b₀, ha₀, hb₀, -, -⟩, -⟩ := hQ
  have hK := hSM.1
  have hS : IsStepConnected G A C B := hK.1.1
  have c : Ctx G A C B r a₀ b₀ := ⟨hG, hK4, hprism, h1, hK, ban_data hK.1.2.1 ha₀ hb₀⟩
  have hpos : 0 < P.length := List.length_pos_iff.mpr (by rintro rfl; simp at hx)
  have h0 := head_eq_getElem hx hpos
  have hl := last_eq_getElem hy hpos
  obtain ⟨j, hj, hjN, hjmin⟩ := exists_min_idx P (fun z => ∃ s ∈ B ∪ C, G.Adj z s)
    ⟨P.length - 1, by omega, by rw [hl]; exact hyBC⟩
  set F : Set V := {z | ∃ i, ∃ hi : i < P.length, i ≤ j ∧ P[i] = z} with hFdef
  have hFP : ∀ z ∈ F, z ∈ P := by
    rintro z ⟨i, hi, -, rfl⟩; exact List.getElem_mem hi
  have hFS : F ⊆ (A ∪ B ∪ C)ᶜ := by
    rintro z ⟨i, hi, hij, rfl⟩ hz
    rcases hz with hz | hz
    · exact (hno' _ (List.getElem_mem hi)).2 (hAB _ hz)
    · by_cases hi0 : i = 0
      · subst hi0
        rw [h0] at hz
        obtain ⟨a, ha, hna⟩ := nonadj_A_of_C hS hz
        exact hna (hxA a ha)
      · apply hjmin (i - 1) (by omega) (by omega)
        refine ⟨P[i], Or.inr hz, ?_⟩
        have := List.IsChain.getElem hc (i - 1) (by omega)
        simpa [show i - 1 + 1 = i by omega] using this
  have hxF : x ∈ F := ⟨0, hpos, Nat.zero_le _, h0⟩
  have hxL : IsLeftStar G A C B x :=
    acomp_leftstar c h3 (hFS hxF) (hno' x (hFP x hxF)).1 (hno' x (hFP x hxF)).2 hxA
  obtain ⟨s, hs, hjs⟩ := hjN
  rcases connected_set_major_or_banister G hG hK4 hprism h1 A C B r hK F hFS
      (chain_seg_connected hc hj) ⟨x, hxF, hxL⟩ ⟨s, hs, P[j], ⟨j, hj, le_rfl, rfl⟩, hjs.symm⟩ with
    ⟨v, hvF, hvM⟩ | ⟨R, hR, hRF⟩
  · rcases h3 v hvM with h | h
    · exact (hno' v (hFP v hvF)).1 h
    · exact (hno' v (hFP v hvF)).2 h
  · obtain ⟨hip, hout, p1, pk, hhd, htl, -, -, -⟩ := id hR
    exact c5_core c hQout hQconn hAB h4 (ban_data hR hhd htl)
      (fun z hz => hno' z (hFP z (hRF z hz)))
end SPGT.S13G
open StrongPerfectGraph.OddPrism
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (hK4 : ¬ AppearsIn K4 G)
    (hprism : ¬ ContainsEvenPrism G) (h1 : ¬ HasOneBreaker G)
    (A C B : Set V) (r : List V) (Q : Set V) (hQ : IsTwoBreaker G A C B r Q)
    (hmax : ∀ Q' : Set V, IsTwoBreaker G A C B r Q' → Q ⊆ Q' → Q' ⊆ Q) :
    ∀ P : List V, P.IsChain G.Adj → ∀ x y : V, P.head? = some x → P.getLast? = some y →
      (∀ a ∈ A, G.Adj x a) → (∃ s ∈ B ∪ C, G.Adj y s) →
      ∃ z ∈ P, z ∈ Q ∨ ∀ q ∈ Q, G.Adj z q :=
  SPGT.S13G.claim5 hG hK4 hprism h1 hQ hmax
