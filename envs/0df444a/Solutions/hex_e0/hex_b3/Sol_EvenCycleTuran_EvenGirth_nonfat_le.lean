-- Prove2me | solution 1 for EvenCycleTuran.EvenGirth.nonfat_le
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:04:14.324586+00:00
-- url     : https://prove2.me/submissions/22804585-22e6-4b07-85bc-ec34fcf7df82

import Mathlib
import Definitions.hex_4e.hex_dd.Def_EvenCycleTuran_EvenGirth_Setting

set_option autoImplicit false
open SimpleGraph Finset

namespace ECTnf
open EvenCycleTuran.EvenGirth

theorem sub_val {n : ℕ} (a b : Fin n) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else n - b.val + a.val := by
  rw [Fin.coe_sub]
  have := a.isLt; have := b.isLt
  split_ifs with h
  · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem cyc_adj {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔ (u.val = v.val + 1 ∨ v.val = u.val + 1 ∨
      (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1)) := by
  rw [cycleGraph_adj', sub_val, sub_val]
  have := u.isLt; have := v.isLt
  split_ifs <;> omega

theorem succ_mod {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    ((t + 1) % n = t % n + 1) ∨ ((t + 1) % n = 0 ∧ t % n = n - 1) := by
  have hr := Nat.mod_lt t (by omega : 0 < n)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)]
  by_cases h : t % n + 1 < n
  · left; exact Nat.mod_eq_of_lt h
  · right
    have : t % n + 1 = n := by omega
    rw [this, Nat.mod_self]; omega

variable {V : Type*} {G : SimpleGraph V} {C : G.Subgraph} {n : ℕ}

def fe (hn : 0 < n) (e : cycleGraph n ≃g C.coe) (t : ℕ) : V :=
  (e ⟨t % n, Nat.mod_lt _ hn⟩).val

theorem fe_mem (hn : 0 < n) (e : cycleGraph n ≃g C.coe) (t : ℕ) : fe hn e t ∈ C.verts :=
  (e _).property

theorem fe_eq_iff (hn : 0 < n) (e : cycleGraph n ≃g C.coe) (t t' : ℕ) :
    fe hn e t = fe hn e t' ↔ t % n = t' % n := by
  unfold fe
  constructor
  · intro h
    have := e.injective (Subtype.val_injective h)
    simpa [Fin.ext_iff] using this
  · intro h
    simp only [h]

theorem fe_mod (hn : 0 < n) (e : cycleGraph n ≃g C.coe) (t : ℕ) :
    fe hn e t = fe hn e (t % n) := by
  rw [fe_eq_iff, Nat.mod_mod]

theorem fe_add_n (hn : 0 < n) (e : cycleGraph n ≃g C.coe) (t : ℕ) :
    fe hn e (t + n) = fe hn e t := by
  rw [fe_eq_iff, Nat.add_mod_right]

theorem fe_adj (hn : 3 ≤ n) (e : cycleGraph n ≃g C.coe) (t : ℕ) :
    C.Adj (fe (by omega) e t) (fe (by omega) e (t + 1)) := by
  have hadj : (cycleGraph n).Adj ⟨t % n, Nat.mod_lt _ (by omega)⟩
      ⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    rw [cyc_adj hn]
    rcases succ_mod (by omega : 2 ≤ n) t with h | h
    · right; left; exact h
    · right; right; right; exact ⟨h.1, h.2⟩
  have h2 := e.map_adj_iff.2 hadj
  rw [Subgraph.coe_adj] at h2
  exact h2

theorem mem_verts_iff (hn : 0 < n) (e : cycleGraph n ≃g C.coe) (v : V) :
    v ∈ C.verts ↔ ∃ t, fe hn e t = v := by
  constructor
  · intro hv
    obtain ⟨m, hm⟩ := e.surjective ⟨v, hv⟩
    refine ⟨m.val, ?_⟩
    unfold fe
    have : (⟨m.val % n, Nat.mod_lt _ hn⟩ : Fin n) = m := by
      ext; simp [Nat.mod_eq_of_lt m.isLt]
    rw [this, hm]
  · rintro ⟨t, rfl⟩; exact fe_mem hn e t

theorem adj_iff (hn : 3 ≤ n) (e : cycleGraph n ≃g C.coe) (u w : V) :
    C.Adj u w ↔ ∃ t, s(u, w) = s(fe (by omega) e t, fe (by omega) e (t + 1)) := by
  constructor
  · intro h
    have hu := C.edge_vert h
    have hw := C.edge_vert h.symm
    obtain ⟨m, hm⟩ := e.surjective ⟨u, hu⟩
    obtain ⟨m', hm'⟩ := e.surjective ⟨w, hw⟩
    have hc : C.coe.Adj ⟨u, hu⟩ ⟨w, hw⟩ := by rw [Subgraph.coe_adj]; exact h
    rw [← hm, ← hm', e.map_adj_iff, cyc_adj hn] at hc
    have hfm : ∀ k : Fin n, fe (by omega) e k.val = (e k).val := by
      intro k; unfold fe
      congr 2; ext; simp [Nat.mod_eq_of_lt k.isLt]
    have hu' : (e m).val = u := by rw [hm]
    have hw' : (e m').val = w := by rw [hm']
    rcases hc with h1 | h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨m'.val, ?_⟩
      rw [← h1, hfm, hfm, hu', hw', Sym2.eq_swap]
    · refine ⟨m.val, ?_⟩
      rw [← h1, hfm, hfm, hu', hw']
    · refine ⟨m'.val, ?_⟩
      have : fe (by omega) e (m'.val + 1) = fe (by omega) e m.val := by
        rw [fe_eq_iff, h1, h2, show n - 1 + 1 = n by omega, Nat.mod_self, Nat.zero_mod]
      rw [this, hfm, hfm, hu', hw', Sym2.eq_swap]
    · refine ⟨m.val, ?_⟩
      have : fe (by omega) e (m.val + 1) = fe (by omega) e m'.val := by
        rw [fe_eq_iff, h1, h2, show n - 1 + 1 = n by omega, Nat.mod_self, Nat.zero_mod]
      rw [this, hfm, hfm, hu', hw']
  · rintro ⟨t, ht⟩
    rcases Sym2.eq_iff.1 ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fe_adj hn e t
    · exact (fe_adj hn e t).symm


theorem fe_val (hn : 0 < n) (e : cycleGraph n ≃g C.coe) (k : Fin n) :
    fe hn e k.val = (e k).val := by
  unfold fe; congr 2; ext; simp [Nat.mod_eq_of_lt k.isLt]

/-- Representation of a residue relative to a base `a < n`. -/
theorem rel_base {a t : ℕ} (ha : a < n) (hn : 0 < n) :
    ∃ d, d < n ∧ (a + d) % n = t % n := by
  have hm := Nat.mod_lt t hn
  by_cases h : a ≤ t % n
  · exact ⟨t % n - a, by omega, by rw [show a + (t % n - a) = t % n by omega, Nat.mod_mod]⟩
  · refine ⟨t % n + n - a, by omega, ?_⟩
    rw [show a + (t % n + n - a) = t % n + n by omega, Nat.add_mod_right, Nat.mod_mod]

variable {l : ℕ}

theorem verts_char (hl : 1 ≤ l) (hn : n = 2 * l) (e : cycleGraph n ≃g C.coe) {a : ℕ} (ha : a < n)
    (v : V) : v ∈ C.verts ↔ ∃ k : Fin (l + 1),
      v = fe (by omega) e (a + k.val) ∨ v = fe (by omega) e (a + n - k.val) := by
  rw [mem_verts_iff (by omega) e]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨d, hd, had⟩ := rel_base (t := t) ha (by omega)
    have h1 : fe (by omega) e t = fe (by omega) e (a + d) := by rw [fe_eq_iff, had]
    by_cases hdl : d ≤ l
    · exact ⟨⟨d, by omega⟩, Or.inl h1⟩
    · refine ⟨⟨n - d, by omega⟩, Or.inr ?_⟩
      rw [h1]; simp only
      congr 1; omega
  · rintro ⟨k, h | h⟩ <;> exact ⟨_, h.symm⟩

theorem adj_char (hl : 2 ≤ l) (hn : n = 2 * l) (e : cycleGraph n ≃g C.coe) {a : ℕ} (ha : a < n)
    (u w : V) : C.Adj u w ↔ ∃ k : Fin l,
      s(u, w) = s(fe (by omega) e (a + k.val), fe (by omega) e (a + (k.val + 1))) ∨
      s(u, w) = s(fe (by omega) e (a + n - k.val), fe (by omega) e (a + n - (k.val + 1))) := by
  rw [adj_iff (by omega) e]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨d, hd, had⟩ := rel_base (t := t) ha (by omega)
    have h1 : fe (by omega) e t = fe (by omega) e (a + d) := by rw [fe_eq_iff, had]
    have h2 : fe (by omega) e (t + 1) = fe (by omega) e (a + d + 1) := by
      rw [fe_eq_iff, Nat.add_mod t, ← had, ← Nat.add_mod]
    rw [h1, h2] at ht
    by_cases hdl : d < l
    · exact ⟨⟨d, hdl⟩, Or.inl (by rw [ht]; rfl)⟩
    · refine ⟨⟨n - d - 1, by omega⟩, Or.inr ?_⟩
      rw [ht, Sym2.eq_swap]
      simp only
      congr 2 <;> omega
  · rintro ⟨k, h | h⟩
    · exact ⟨a + k.val, by rw [h]; rfl⟩
    · refine ⟨a + n - (k.val + 1), ?_⟩
      rw [h, Sym2.eq_swap]
      congr 3
      omega

theorem path1 (hl : 2 ≤ l) (hn : n = 2 * l) (e : cycleGraph n ≃g C.coe) (a : ℕ) :
    IsPathOfLength G l (fe (by omega) e a) (fe (by omega) e (a + l))
      (fun k : Fin (l + 1) => fe (by omega) e (a + k.val)) := by
  refine ⟨?_, by simp, by simp, ?_⟩
  · intro k k' h
    simp only at h
    rw [fe_eq_iff] at h
    have h' : k.val ≡ k'.val [MOD n] := Nat.ModEq.add_left_cancel' a h
    unfold Nat.ModEq at h'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact Fin.ext h'
  · intro i
    simp only [Fin.coe_castSucc, Fin.val_succ]
    exact C.adj_sub (fe_adj (by omega) e (a + i.val))

theorem path2 (hl : 2 ≤ l) (hn : n = 2 * l) (e : cycleGraph n ≃g C.coe) (a : ℕ) :
    IsPathOfLength G l (fe (by omega) e a) (fe (by omega) e (a + l))
      (fun k : Fin (l + 1) => fe (by omega) e (a + n - k.val)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k k' h
    simp only at h
    rw [fe_eq_iff] at h
    have hk := k.isLt; have hk' := k'.isLt
    rw [show a + n - k.val = (a + n - l) + (l - k.val) by omega,
      show a + n - k'.val = (a + n - l) + (l - k'.val) by omega] at h
    have h' : (l - k.val) ≡ (l - k'.val) [MOD n] := Nat.ModEq.add_left_cancel' _ h
    unfold Nat.ModEq at h'
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
    exact Fin.ext (by omega)
  · simp only [Fin.val_zero, Nat.sub_zero]
    exact fe_add_n (by omega) e a
  · simp only [Fin.val_last]
    congr 1; omega
  · intro i
    simp only [Fin.coe_castSucc, Fin.val_succ]
    have := fe_adj (by omega) e (a + n - (i.val + 1))
    rw [show a + n - (i.val + 1) + 1 = a + n - i.val by omega] at this
    exact C.adj_sub this.symm

theorem p1_ne_p2 (hl : 2 ≤ l) (hn : n = 2 * l) (e : cycleGraph n ≃g C.coe) (a : ℕ) :
    (fun k : Fin (l + 1) => fe (by omega) e (a + k.val)) ≠
      (fun k : Fin (l + 1) => fe (by omega) e (a + n - k.val)) := by
  intro h
  have h1 := congrFun h ⟨1, by omega⟩
  simp only at h1
  rw [fe_eq_iff, show a + n - 1 = (a + 1) + (n - 2) by omega] at h1
  have h0 : (a + 1) + 0 ≡ (a + 1) + (n - 2) [MOD n] := by rw [add_zero]; exact h1
  have h' : 0 ≡ n - 2 [MOD n] := Nat.ModEq.add_left_cancel' (a + 1) h0
  unfold Nat.ModEq at h'
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h'
  omega


theorem rev_path {G : SimpleGraph V} {a b : V} {q : Fin (l + 1) → V}
    (h : IsPathOfLength G l a b q) : IsPathOfLength G l b a (q ∘ Fin.rev) := by
  obtain ⟨hinj, h0, hl, hadj⟩ := h
  refine ⟨hinj.comp Fin.rev_injective, by simp [hl], by simp [h0], ?_⟩
  intro i
  simp only [Function.comp, Fin.rev_castSucc, Fin.rev_succ]
  exact (hadj (Fin.rev i)).symm

theorem pathCount_symm [Fintype V] (G : SimpleGraph V) (x y : V) :
    pathCount G l x y = pathCount G l y x := by
  classical
  unfold pathCount
  exact Fintype.card_congr
    { toFun := fun q => ⟨q.1 ∘ Fin.rev, rev_path q.2⟩
      invFun := fun q => ⟨q.1 ∘ Fin.rev, rev_path q.2⟩
      left_inv := fun q => by ext k; simp
      right_inv := fun q => by ext k; simp }

theorem main [Fintype V] (G : SimpleGraph V) (hl : 2 ≤ l) :
    nonFatCycleCount G l ≤ (4 * l ^ 2 - 1).choose 2 * (Fintype.card V).choose 2 := by
  classical
  set ι := Fintype.equivFin V
  have hn0 : 0 < 2 * l := by omega
  let PS : V → V → Finset (Fin (l + 1) → V) :=
    fun x y => univ.filter (fun q => IsPathOfLength G l x y q)
  have hPS : ∀ x y, (PS x y).card = pathCount G l x y := by
    intro x y
    unfold pathCount
    rw [Fintype.card_subtype]
  let Pr : Finset (V × V) :=
    univ.filter (fun xy => ι xy.1 < ι xy.2 ∧ ¬ IsFatPair G l xy.1 xy.2)
  let T : Finset ((V × V) × Finset (Fin (l + 1) → V)) :=
    Pr.biUnion (fun xy => ((PS xy.1 xy.2).powersetCard 2).image (fun S => (xy, S)))
  let VR : Finset (Fin (l + 1) → V) → V → Prop := fun S v => ∃ P ∈ S, ∃ k, v = P k
  let ER : Finset (Fin (l + 1) → V) → V → V → Prop :=
    fun S u w => ∃ P ∈ S, ∃ k : Fin l, s(u, w) = s(P k.castSucc, P k.succ)
  have key : ∀ C : G.Subgraph, IsCycleCopy G (2 * l) C ∧ ¬ IsFatCycle G l C →
      ∃ d ∈ T, (∀ v, v ∈ C.verts ↔ VR d.2 v) ∧ (∀ u w, C.Adj u w ↔ ER d.2 u w) := by
    rintro C ⟨⟨e⟩, hnf⟩
    unfold IsFatCycle at hnf
    push_neg at hnf
    obtain ⟨i, j, hij, hnfat⟩ := hnf e
    have hj := j.isLt
    have hfi : fe hn0 e i.val = (e i).val := fe_val hn0 e i
    have hfj : fe hn0 e (i.val + l) = (e j).val := by
      have := fe_val hn0 e j
      rw [hij] at this; exact this
    have hne : fe hn0 e i.val ≠ fe hn0 e (i.val + l) := by
      rw [Ne, fe_eq_iff, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have e2 : fe hn0 e (i.val + l + l) = fe hn0 e i.val := by
      rw [show i.val + l + l = i.val + 2 * l by omega, fe_add_n]
    obtain ⟨a, ha, hxy, hnf2⟩ : ∃ a, a < 2 * l ∧ ι (fe hn0 e a) < ι (fe hn0 e (a + l)) ∧
        ¬ IsFatPair G l (fe hn0 e a) (fe hn0 e (a + l)) := by
      by_cases hlt : ι (fe hn0 e i.val) < ι (fe hn0 e (i.val + l))
      · refine ⟨i.val, by omega, hlt, ?_⟩
        rw [hfi, hfj]; exact hnfat
      · refine ⟨i.val + l, by omega, ?_, ?_⟩
        · rw [e2]
          have : ι (fe hn0 e (i.val + l)) ≠ ι (fe hn0 e i.val) :=
            fun h => hne (ι.injective h).symm
          exact lt_of_le_of_ne (not_lt.1 hlt) this
        · rw [e2]
          unfold IsFatPair at hnfat ⊢
          rw [pathCount_symm, hfi, hfj]; exact hnfat
    let P1 : Fin (l + 1) → V := fun k => fe hn0 e (a + k.val)
    let P2 : Fin (l + 1) → V := fun k => fe hn0 e (a + 2 * l - k.val)
    refine ⟨((fe hn0 e a, fe hn0 e (a + l)), {P1, P2}), ?_, ?_, ?_⟩
    · simp only [T, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨(fe hn0 e a, fe hn0 e (a + l)), ?_, {P1, P2}, ?_, rfl⟩
      · simp only [Pr, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hxy, hnf2⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨?_, Finset.card_pair (p1_ne_p2 hl rfl e a)⟩
        intro P hP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        simp only [PS, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hP with rfl | rfl
        · exact path1 hl rfl e a
        · exact path2 hl rfl e a
    · intro v
      rw [verts_char (by omega) rfl e ha]
      simp only [VR, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, h | h⟩
        · exact ⟨P1, Or.inl rfl, k, h⟩
        · exact ⟨P2, Or.inr rfl, k, h⟩
      · rintro ⟨P, hP | hP, k, h⟩ <;> subst hP
        · exact ⟨k, Or.inl h⟩
        · exact ⟨k, Or.inr h⟩
    · intro u w
      rw [adj_char hl rfl e ha]
      simp only [ER, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨k, h | h⟩
        · exact ⟨P1, Or.inl rfl, k, by simpa [P1] using h⟩
        · exact ⟨P2, Or.inr rfl, k, by simpa [P2] using h⟩
      · rintro ⟨P, hP | hP, k, h⟩ <;> subst hP
        · exact ⟨k, Or.inl (by simpa [P1] using h)⟩
        · exact ⟨k, Or.inr (by simpa [P2] using h)⟩
  choose! φ hφT hφV hφA using key
  have hPr : Pr.card ≤ (Fintype.card V).choose 2 := by
    rw [← Finset.card_univ, ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (fun xy => ({xy.1, xy.2} : Finset V)) ?_ ?_
    · intro xy hxy
      have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hxy)).2.1
      have hne : xy.1 ≠ xy.2 := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hne⟩
    · intro xy hxy xy' hxy' heq
      have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hxy)).2.1
      have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 hxy')).2.1
      simp only at heq
      have a1 : xy.1 ∈ ({xy'.1, xy'.2} : Finset V) := by rw [← heq]; simp
      have a2 : xy.2 ∈ ({xy'.1, xy'.2} : Finset V) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at a1 a2
      obtain ⟨x1, y1⟩ := xy
      obtain ⟨x2, y2⟩ := xy'
      simp only at a1 a2 h h' ⊢
      rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl
      · exact absurd h (lt_irrefl _)
      · rfl
      · exact absurd (h.trans h') (lt_irrefl _)
      · exact absurd h (lt_irrefl _)
  unfold nonFatCycleCount
  let φ' : G.Subgraph → Option ((V × V) × Finset (Fin (l + 1) → V)) := fun C =>
    if h : IsCycleCopy G (2 * l) C ∧ ¬ IsFatCycle G l C then some (φ C h) else none
  calc _ ≤ (T.image some).card := by
        refine Finset.card_le_card_of_injOn φ' ?_ ?_
        · intro C hC
          have p := (Finset.mem_filter.1 (Finset.mem_coe.1 hC)).2
          simp only [φ', dif_pos p, Finset.mem_coe]
          exact Finset.mem_image_of_mem _ (hφT C p)
        · intro C hC C' hC' h
          have p := (Finset.mem_filter.1 (Finset.mem_coe.1 hC)).2
          have p' := (Finset.mem_filter.1 (Finset.mem_coe.1 hC')).2
          simp only [φ', dif_pos p, dif_pos p', Option.some.injEq] at h
          apply Subgraph.ext
          · ext v; rw [hφV C p, hφV C' p', h]
          · funext u w; apply propext; rw [hφA C p, hφA C' p', h]
    _ ≤ T.card := Finset.card_image_le
    _ ≤ ∑ xy ∈ Pr, (((PS xy.1 xy.2).powersetCard 2).image (fun S => (xy, S))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _xy ∈ Pr, (4 * l ^ 2 - 1).choose 2 := by
        refine Finset.sum_le_sum (fun xy hxy => ?_)
        refine le_trans Finset.card_image_le ?_
        rw [Finset.card_powersetCard, hPS]
        apply Nat.choose_le_choose
        have := (Finset.mem_filter.1 hxy).2.2
        unfold IsFatPair at this
        omega
    _ = Pr.card * (4 * l ^ 2 - 1).choose 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (4 * l ^ 2 - 1).choose 2 * (Fintype.card V).choose 2 := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hPr
  exact le_rfl

end ECTnf

open EvenCycleTuran.EvenGirth in
theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) (hl : 2 ≤ l)
    (hG : EvenCycleTuran.C4Count.CycleFree (Set.Icc 3 (2 * l - 1)) G) :
    nonFatCycleCount G l ≤ (4 * l ^ 2 - 1).choose 2 * (Fintype.card V).choose 2 :=
  ECTnf.main G hl

#print axioms solution
