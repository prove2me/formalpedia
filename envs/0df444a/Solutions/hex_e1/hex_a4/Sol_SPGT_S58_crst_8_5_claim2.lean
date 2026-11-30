-- Prove2me | solution 1 for SPGT.S58.crst_8_5_claim2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:25:20.07715+00:00
-- url     : https://prove2.me/submissions/daa59e66-ee19-4a1a-8ba3-7ba7953cac37

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_dd.hex_ab.Thm_SPGT_S58_crst_5_8
import Theorems.hex_f3.hex_22.Thm_SPGT_S58_outcome1_enlargement

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem deg3 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J) (w : W) :
    ∃ v₁ v₂ v₃, J.Adj w v₁ ∧ J.Adj w v₂ ∧ J.Adj w v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
  classical
  by_contra hcon
  push Not at hcon
  let T : Finset W := Finset.univ.filter (fun v => J.Adj w v)
  have hT : T.card ≤ 2 := by
    by_contra hT
    push Not at hT
    obtain ⟨v₁, h1, v₂, h2, v₃, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hT
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 h3
    exact h23 (hcon v₁ v₂ v₃ h1 h2 h3 h12 h13)
  have hc := hJ.2 T hT
  have hwT : w ∉ T := by simp [T]
  obtain ⟨z, hz⟩ : ∃ z, z ∉ T ∧ z ≠ w := by
    by_contra hz
    push Not at hz
    have : (Finset.univ : Finset W) ⊆ insert w T := by
      intro z _
      by_cases h : z ∈ T
      · exact Finset.mem_insert_of_mem h
      · rw [hz z h]; exact Finset.mem_insert_self _ _
    have := Finset.card_le_card this
    have h2 := Finset.card_insert_le w T
    have h4 := hJ.1
    simp only [Finset.card_univ] at this
    omega
  obtain ⟨p⟩ := hc.preconnected ⟨w, by simpa using hwT⟩ ⟨z, by simpa using hz.1⟩
  cases p with
  | nil => exact hz.2 rfl
  | @cons _ x _ h _ =>
    rw [SimpleGraph.comap_adj] at h
    have hx := x.2
    simp only [Function.Embedding.subtype_apply] at h
    exact hx (by simp [T, h])

theorem nbr_ne {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (w a : W) : ∃ v, J.Adj w v ∧ v ≠ a := by
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 J hJ w
  by_cases h : v₁ = a
  · exact ⟨v₂, h2, fun e => h12 (h.trans e.symm)⟩
  · exact ⟨v₁, h1, h⟩

theorem nbr_ne2 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (w a b : W) : ∃ v, J.Adj w v ∧ v ≠ a ∧ v ≠ b := by
  obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 J hJ w
  by_cases ha1 : v₁ = a
  · by_cases hb2 : v₂ = b
    · exact ⟨v₃, h3, fun e => h13 (ha1.trans e.symm), fun e => h23 (hb2.trans e.symm)⟩
    · exact ⟨v₂, h2, fun e => h12 (ha1.trans e.symm), hb2⟩
  · by_cases hb1 : v₁ = b
    · by_cases ha2 : v₂ = a
      · exact ⟨v₃, h3, fun e => h23 (ha2.trans e.symm), fun e => h13 (hb1.trans e.symm)⟩
      · exact ⟨v₂, h2, ha2, fun e => h12 (hb1.trans e.symm)⟩
    · exact ⟨v₁, h1, ha1, hb1⟩

theorem two_nbrs_ne {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (w a : W) : ∃ v₁ v₂, J.Adj w v₁ ∧ J.Adj w v₂ ∧ v₁ ≠ v₂ ∧ v₁ ≠ a ∧ v₂ ≠ a := by
  obtain ⟨v₁, h1, h1a⟩ := nbr_ne J hJ w a
  obtain ⟨v₂, h2, h2a, h21⟩ := nbr_ne2 J hJ w a v₁
  exact ⟨v₁, v₂, h1, h2, fun e => h21 e.symm, h1a, h2a⟩

section strip
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}

theorem ss_same_edge (hS : IsStripSystem J G S N) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d)
    {z : V} (h1 : z ∈ S a b) (h2 : z ∈ S c d) : s(a, b) = s(c, d) := by
  by_contra h
  exact Set.disjoint_left.mp (hS.2.1 a b c d hab hcd h) h1 h2

theorem ss_N_end (hS : IsStripSystem J G S N) {t a b : W} (hab : J.Adj a b) {z : V}
    (hz : z ∈ N t) (hzS : z ∈ S a b) : t = a ∨ t = b := by
  obtain ⟨c, htc, hc⟩ := hS.2.2.1 t z hz
  have := ss_same_edge hS htc hab hc hzS
  rcases Sym2.eq_iff.mp this with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

theorem rung_reverse' {u v : W} (hsym : S u v = S v u) {Q : List V}
    (hQ : IsRung G S N u v Q) : IsRung G S N v u Q.reverse := by
  obtain ⟨hP, hSm, hNu, hNv⟩ := hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simpa using hP.1, List.nodup_reverse.mpr hP.2.1, ?_⟩
    intro i j
    have hi := i.2; have hj := j.2
    simp only [List.length_reverse] at hi hj
    simp only [List.get_eq_getElem, List.getElem_reverse]
    have := hP.2.2 ⟨Q.length - 1 - i.1, by omega⟩ ⟨Q.length - 1 - j.1, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
  · intro z hz; rw [← hsym]; exact hSm z (List.mem_reverse.mp hz)
  · intro z hz; rw [List.head?_reverse]; exact hNv z (List.mem_reverse.mp hz)
  · intro z hz; rw [List.getLast?_reverse]; exact hNu z (List.mem_reverse.mp hz)

theorem rung_reverse (hS : IsStripSystem J G S N) {u v : W} (huv : J.Adj u v) {Q : List V}
    (hQ : IsRung G S N u v Q) : IsRung G S N v u Q.reverse :=
  rung_reverse' (hS.1 u v huv) hQ

theorem choice_exists [Fintype W] (hS : IsStripSystem J G S N) (Q : W → W → List V)
    (hQ : ∀ u v, J.Adj u v → IsRung G S N u v (Q u v)) :
    ∃ R, IsChoiceOfRungs J G S N R ∧ ∀ u v, J.Adj u v → R u v = Q u v ∨ R u v = (Q v u).reverse := by
  classical
  let e := Fintype.equivFin W
  let R : W → W → List V := fun u v => if (e u).1 ≤ (e v).1 then Q u v else (Q v u).reverse
  refine ⟨R, fun u v huv => ⟨?_, ?_⟩, fun u v huv => ?_⟩
  · simp only [R]
    split_ifs
    · exact hQ u v huv
    · exact rung_reverse hS huv.symm (hQ v u huv.symm)
  · simp only [R]
    have hne : (e u).1 ≠ (e v).1 := by
      intro h; exact huv.ne (e.injective (Fin.ext h))
    split_ifs with h1 h2 h2
    · omega
    · simp
    · rfl
    · omega
  · simp only [R]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem choice_app_sub {R : W → W → List V} (hR : ∀ u v, J.Adj u v → IsRung G S N u v (R u v)) :
    appVerts J R ⊆ ssVerts J S := by
  rintro y ⟨u, v, huv, hy⟩
  exact ⟨u, v, huv, (hR u v huv).2.1 y hy⟩

end strip

theorem app_same_edge {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) {a b c d : W} (hab : J.Adj a b) (hcd : J.Adj c d) {z : V}
    (h1 : z ∈ R a b) (h2 : z ∈ R c d) : s(a, b) = s(c, d) := by
  by_contra h
  exact hR.2.1 a b c d hab hcd h z h1 h2

theorem head_mem {V : Type*} {l : List V} {x : V} (h : l.head? = some x) : x ∈ l :=
  List.mem_of_head? h

theorem last_mem {V : Type*} {l : List V} {x : V} (h : l.getLast? = some x) : x ∈ l :=
  List.mem_of_getLast? h

theorem sym2_mem_left {W : Type*} {a b c d : W} (h : s(a, b) = s(c, d)) : c = a ∨ c = b := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1.symm
  · exact Or.inr h2.symm

theorem conn_of_path {V : Type*} (G : SimpleGraph V) (l : List V) (hl : IsInducedPath G l) :
    IsConnectedSet G {z | z ∈ l} := by
  have hadj : ∀ i (h : i + 1 < l.length), G.Adj l[i] l[i+1] := by
    intro i h
    have := (hl.2.2 ⟨i, by omega⟩ ⟨i+1, h⟩).2 (Or.inl rfl)
    simpa using this
  have reach : ∀ k (hk : k < l.length),
      (G.induce {z | z ∈ l}).Reachable ⟨l[0], List.getElem_mem (by omega)⟩ ⟨l[k], List.getElem_mem hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show G.Adj l[k] l[k+1]
      exact hadj k hk
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  exact (reach i hi).symm.trans (reach j hj)

end S58l

namespace S58l

theorem sym2_has {W : Type*} {c d b e : W} (h : s(c, d) = s(b, e)) : c = b ∨ d = b := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

theorem head_exists {V : Type*} {l : List V} (h : l ≠ []) : ∃ x, l.head? = some x := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, rfl⟩

theorem appN_not_on {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) {b₁ b₂ : W} (hb : J.Adj b₁ b₂) {r₁ x : V}
    (hr : (R b₁ b₂).head? = some r₁) (hx : x ∈ appN J R b₁) (hxr : x ≠ r₁) : x ∉ R b₁ b₂ := by
  intro hxR
  obtain ⟨u, hb1u, hh⟩ := hx
  have e := app_same_edge hR hb1u hb (head_mem hh) hxR
  rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h, -⟩
  · subst h; rw [hr] at hh; exact hxr (Option.some.inj hh).symm
  · exact hb.ne h

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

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

theorem ip_append {G : SimpleGraph V} : ∀ (B : List V) (A : List V), IsInducedPath G A → IsInducedPath G B →
    (∀ x ∈ A, x ∉ B) → (∀ x ∈ A, ∀ y ∈ B, G.Adj x y ↔ A.getLast? = some x ∧ B.head? = some y) →
    IsInducedPath G (A ++ B)
  | [], _, _, hB, _, _ => absurd rfl hB.1
  | [b], A, hA, _, hd, hc => by
    refine ip_append_single hA (fun hb => hd b hb (by simp)) ?_
    intro x hx
    rw [hc x hx b (by simp)]
    simp
  | b :: c :: B', A, hA, hB, hd, hc => by
    have hA' : IsInducedPath G (A ++ [b]) := by
      refine ip_append_single hA (fun hb => hd b hb (by simp)) ?_
      intro x hx
      rw [hc x hx b (by simp)]
      simp
    have hB' : IsInducedPath G (c :: B') := by
      have := ip_drop hB (k := 1) (by simp)
      simpa using this
    have hnd := hB.2.1
    have key := ip_append (c :: B') (A ++ [b]) hA' hB' ?_ ?_
    · simpa using key
    · intro x hx hx'
      rcases List.mem_append.mp hx with hx | hx
      · exact hd x hx (List.mem_cons_of_mem _ hx')
      · simp at hx; subst hx
        exact (List.nodup_cons.mp hnd).1 hx'
    · intro x hx y hy
      rw [List.getLast?_append, List.getLast?_singleton]
      simp only [Option.some_or, List.head?_cons, Option.some.injEq]
      rcases List.mem_append.mp hx with hx | hx
      · have hxb : x ≠ b := fun e => hd x hx (e ▸ List.mem_cons_self)
        rw [hc x hx y (List.mem_cons_of_mem _ hy)]
        simp only [List.head?_cons, Option.some.injEq]
        constructor
        · rintro ⟨-, rfl⟩
          exact absurd hy (List.nodup_cons.mp hnd).1
        · rintro ⟨h, -⟩; exact absurd h.symm hxb
      · simp at hx; subst hx
        obtain ⟨k, hk, rfl⟩ := exists_index hy
        have := ip_adj_iff hB (i := 0) (j := k + 1) (by simp) (by simp at hk ⊢; omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this
        rw [this]
        constructor
        · intro h
          refine ⟨rfl, ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0; simp
        · rintro ⟨-, h⟩
          rcases k with _ | k
          · simp
          · exfalso
            simp only [List.getElem_cons_succ] at h
            have hnd' := (List.nodup_cons.mp hnd).2
            have := idx_inj hnd' (i := 0) (j := k + 1) (by simp) (by simp at hk ⊢; omega)
              (by simpa using h)
            omega

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

section
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}

theorem choice_update [DecidableEq W] (hS : IsStripSystem J G S N) {R : W → W → List V}
    (hR : IsChoiceOfRungs J G S N R) {a b : W} (hab : J.Adj a b) {Q : List V}
    (hQ : IsRung G S N a b Q) :
    ∃ R', IsChoiceOfRungs J G S N R' ∧ R' a b = Q ∧ ∀ c d, s(c, d) ≠ s(a, b) → R' c d = R c d := by
  let R' : W → W → List V := fun c d =>
    if c = a ∧ d = b then Q else if c = b ∧ d = a then Q.reverse else R c d
  have hne : a ≠ b := hab.ne
  have hR'1 : ∀ c d, s(c, d) ≠ s(a, b) → R' c d = R c d := by
    intro c d hcd
    have h1 : ¬ (c = a ∧ d = b) := by rintro ⟨rfl, rfl⟩; exact hcd rfl
    have h2 : ¬ (c = b ∧ d = a) := by rintro ⟨rfl, rfl⟩; exact hcd Sym2.eq_swap
    simp only [R', h1, h2, if_false]
  have hab' : R' a b = Q := by simp [R']
  have hba' : R' b a = Q.reverse := by simp [R', hne.symm]
  refine ⟨R', fun c d hcd => ?_, hab', hR'1⟩
  by_cases h1 : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h1
    rw [hab', hba']; exact ⟨hQ, rfl⟩
  · by_cases h2 : c = b ∧ d = a
    · obtain ⟨rfl, rfl⟩ := h2
      rw [hab', hba']; exact ⟨rung_reverse hS hab hQ, by simp⟩
    · have e : s(c, d) ≠ s(a, b) := by
        intro e
        rcases Sym2.eq_iff.mp e with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact h1 ⟨h, h'⟩
        · exact h2 ⟨h, h'⟩
      have e' : s(d, c) ≠ s(a, b) := by rw [Sym2.eq_swap]; exact e
      rw [hR'1 c d e, hR'1 d c e']
      exact hR c d hcd

theorem extend_strip [Fintype W] (hS : IsStripSystem J G S N) {u v : W} (huv : J.Adj u v)
    (F : Set V) (p₁ : V) (hp₁ : p₁ ∈ F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hrung : ∀ f ∈ F, ∃ Q, IsRung G (fun a b => S a b ∪ {y | y ∈ F ∧ s(a, b) = s(u, v)})
      (fun a => N a ∪ {y | y = p₁ ∧ a = v}) u v Q ∧ f ∈ Q)
    (hdisj : ∀ w x, J.Adj w x → u ≠ w → u ≠ x → v ≠ w → v ≠ x → ∀ f ∈ F, ∀ z ∈ S w x, ¬ G.Adj f z)
    (hu : ∀ w, J.Adj u w → w ≠ v → ∀ f ∈ F, ∀ z ∈ S u w, ¬ G.Adj f z)
    (hv : ∀ w, J.Adj v w → w ≠ u → ∀ f ∈ F, ∀ z ∈ S v w, (G.Adj f z ↔ f = p₁ ∧ z ∈ N v)) :
    ¬ IsMaximalSS J G S N := by
  intro hmax
  set S' : W → W → Set V := fun a b => S a b ∪ {y | y ∈ F ∧ s(a, b) = s(u, v)} with hS'
  set N' : W → Set V := fun a => N a ∪ {y | y = p₁ ∧ a = v} with hN'
  have hNsub : ∀ a, ∀ z ∈ N a, z ∈ ssVerts J S := by
    intro a z hz
    obtain ⟨c, hac, hc⟩ := hS.2.2.1 a z hz
    exact ⟨a, c, hac, hc⟩
  have hSsub : ∀ a b, J.Adj a b → ∀ z ∈ S a b, z ∈ ssVerts J S := fun a b h z hz => ⟨a, b, h, hz⟩
  have hFN : ∀ f ∈ F, ∀ a, f ∉ N a := fun f hf a h => hFd f hf (hNsub a f h)
  have hFS : ∀ f ∈ F, ∀ a b, J.Adj a b → f ∉ S a b := fun f hf a b h hm => hFd f hf (hSsub a b h f hm)

  have old_rung : ∀ a b, J.Adj a b → ∀ Q, IsRung G S N a b Q → IsRung G S' N' a b Q := by
    intro a b hab Q hQ
    obtain ⟨hP, hSm, hNa, hNb⟩ := hQ
    have hp1Q : p₁ ∉ Q := fun h => hFS p₁ hp₁ a b hab (hSm p₁ h)
    refine ⟨hP, fun z hz => Or.inl (hSm z hz), fun z hz => ?_, fun z hz => ?_⟩
    · rw [← hNa z hz]
      constructor
      · rintro (h | ⟨rfl, -⟩)
        · exact h
        · exact absurd hz hp1Q
      · exact fun h => Or.inl h
    · rw [← hNb z hz]
      constructor
      · rintro (h | ⟨rfl, -⟩)
        · exact h
        · exact absurd hz hp1Q
      · exact fun h => Or.inl h
  have hsym' : ∀ a b, J.Adj a b → S' a b = S' b a := by
    intro a b hab
    simp only [hS', hS.1 a b hab, Sym2.eq_swap (a := a) (b := b)]
  have hS'strip : IsStripSystem J G S' N' := by
    refine ⟨hsym', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d hab hcd hne
      rw [Set.disjoint_left]
      rintro z (hz | ⟨hzF, hz1⟩) (hz' | ⟨hzF', hz2⟩)
      · exact Set.disjoint_left.mp (hS.2.1 a b c d hab hcd hne) hz hz'
      · exact hFS z hzF' a b hab hz
      · exact hFS z hzF c d hcd hz'
      · exact hne (hz1.trans hz2.symm)
    · rintro a z (hz | ⟨rfl, rfl⟩)
      · obtain ⟨c, hac, hc⟩ := hS.2.2.1 a z hz
        exact ⟨c, hac, Or.inl hc⟩
      · exact ⟨u, huv.symm, Or.inr ⟨hp₁, Sym2.eq_swap⟩⟩
    · rintro a b hab z (hz | ⟨hzF, he⟩)
      · obtain ⟨Q, hQ, hzQ⟩ := hS.2.2.2.1 a b hab z hz
        exact ⟨Q, old_rung a b hab Q hQ, hzQ⟩
      · obtain ⟨Q, hQ, hzQ⟩ := hrung z hzF
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Q, hQ, hzQ⟩
        · exact ⟨Q.reverse, rung_reverse' (hsym' b a huv) hQ, List.mem_reverse.mpr hzQ⟩
    · intro a b c d hab hcd h1 h2 h3 h4
      rintro y (hy | ⟨hyF, hy1⟩) z (hz | ⟨hzF, hz1⟩)
      · exact hS.2.2.2.2.1 a b c d hab hcd h1 h2 h3 h4 y hy z hz
      · rcases Sym2.eq_iff.mp hz1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro hadj; exact hdisj a b hab (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4) z hzF y hy hadj.symm
        · intro hadj; exact hdisj a b hab (Ne.symm h2) (Ne.symm h4) (Ne.symm h1) (Ne.symm h3) z hzF y hy hadj.symm
      · rcases Sym2.eq_iff.mp hy1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hdisj c d hcd h1 h2 h3 h4 y hyF z hz
        · exact hdisj c d hcd h3 h4 h1 h2 y hyF z hz
      · exfalso
        rcases Sym2.eq_iff.mp (hy1.trans hz1.symm) with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact h1 rfl
        · exact h2 rfl
    · intro a b c hab hac hbc
      have hyN' : ∀ y, y ∉ F → (y ∈ N' a ↔ y ∈ N a) := by
        intro y hy
        constructor
        · rintro (h | ⟨rfl, -⟩)
          · exact h
          · exact absurd hp₁ hy
        · exact fun h => Or.inl h

      have step : ∀ b c, J.Adj a b → J.Adj a c → b ≠ c → ∀ y ∈ F, s(a, b) = s(u, v) →
          ∀ z ∈ S a c, (G.Adj y z ↔ y ∈ N' a ∧ z ∈ N' a) := by
        intro b c hab hac hbc y hyF he z hz
        have hzF : z ∉ F := fun h => hFS z h a c hac hz
        rw [hyN' z hzF]
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [iff_false_intro (hu c hac (Ne.symm hbc) y hyF z hz)]
          simp only [false_iff, not_and]
          rintro (h | ⟨-, h⟩)
          · exact absurd h (hFN y hyF a)
          · exact absurd h huv.ne
        · rw [hv c hac (Ne.symm hbc) y hyF z hz]
          constructor
          · rintro ⟨rfl, h⟩; exact ⟨Or.inr ⟨rfl, rfl⟩, h⟩
          · rintro ⟨(h | ⟨rfl, -⟩), h'⟩
            · exact absurd h (hFN y hyF _)
            · exact ⟨rfl, h'⟩
      rintro y (hy | ⟨hyF, hy1⟩) z (hz | ⟨hzF, hz1⟩)
      · have hyF : y ∉ F := fun h => hFS y h a b hab hy
        have hzF : z ∉ F := fun h => hFS z h a c hac hz
        rw [hyN' y hyF, hyN' z hzF]
        exact hS.2.2.2.2.2.1 a b c hab hac hbc y hy z hz
      · rw [G.adj_comm, and_comm]
        exact step c b hac hab (Ne.symm hbc) z hzF hz1 y hy
      · exact step b c hab hac hbc y hyF hy1 z hz
      · exfalso
        rcases Sym2.eq_iff.mp (hy1.trans hz1.symm) with ⟨-, h⟩ | ⟨rfl, rfl⟩
        · exact hbc h
        · exact hab.ne rfl
    · obtain ⟨Rs, hRs, hcyc⟩ := hS.2.2.2.2.2.2
      exact ⟨Rs, fun a b hab => ⟨old_rung a b hab _ (hRs a b hab).1, (hRs a b hab).2⟩, hcyc⟩
  apply hmax.2
  refine ⟨S', N', hS'strip, ?_, ?_, ?_⟩
  · rw [Set.ssubset_iff_of_subset]
    · refine ⟨p₁, ⟨u, v, huv, Or.inr ⟨hp₁, rfl⟩⟩, hFd p₁ hp₁⟩
    · rintro z ⟨a, b, hab, hz⟩; exact ⟨a, b, hab, Or.inl hz⟩
  · intro a b hab
    ext z
    constructor
    · rintro ⟨hz | ⟨hzF, -⟩, hzS⟩
      · exact hz
      · exact absurd hzS (hFd z hzF)
    · intro hz; exact ⟨Or.inl hz, a, b, hab, hz⟩
  · intro a z hz; exact Or.inl hz

end

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem sym2_same_left {W : Type*} {a b c : W} (h : s(a, b) = s(a, c)) (hab : a ≠ b) : b = c := by
  rcases Sym2.eq_iff.mp h with ⟨-, h'⟩ | ⟨-, h'⟩
  · exact h'
  · exact absurd h'.symm hab

theorem rung_head_N {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V}
    {N : W → Set V} {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) {a b : W} (hab : J.Adj a b)
    {r : V} (hr : (R a b).head? = some r) : r ∈ N a :=
  ((hRc a b hab).1.2.2.1 r (head_mem hr)).mpr hr

theorem appN_sub_N {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V}
    {N : W → Set V} {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) {a : W} {r : V}
    (hr : r ∈ appN J R a) : r ∈ N a := by
  obtain ⟨b, hab, hh⟩ := hr
  exact rung_head_N hRc hab hh

theorem a_full {W V : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {J : SimpleGraph W} (hJ : IsThreeConn J) {S : W → W → Set V} {N : W → Set V}
    (hS : IsStripSystem J G S N) {F : Set V}
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) (hRapp : IsAppearance J G R)
    {P : List V} (hP : IsInducedPath G P) (hPF : ∀ z ∈ P, z ∈ F) {p₁ p₂ : V}
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂) {b₁ b₂ : W} (hb : J.Adj b₁ b₂) {r₁ : V}
    (hr1 : (R b₁ b₂).head? = some r₁)
    (hpa : ∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x)
    {y : V} (hyR : y ∈ R b₁ b₂) (hyr : y ≠ r₁) (hpy : G.Adj p₂ y) :
    {z | z ∈ P} = F := by
  have hRb := (hRc b₁ b₂ hb).1
  by_contra hne
  have hloc' := hmin {z | z ∈ P} (fun z hz => hPF z hz) hne (conn_of_path G P hP)
  obtain ⟨w1, w2, h1a, h2a, hw12, hw1, hw2⟩ := two_nbrs_ne J hJ b₁ b₂
  obtain ⟨x1, hx1⟩ := head_exists (hRc b₁ w1 h1a).1.1.1
  obtain ⟨x2, hx2⟩ := head_exists (hRc b₁ w2 h2a).1.1.1
  have hne1 : x1 ≠ r₁ := by
    intro e; subst e
    exact hw1 (sym2_same_left (app_same_edge hRapp h1a hb (head_mem hx1) (head_mem hr1)) h1a.ne)
  have hne2 : x2 ≠ r₁ := by
    intro e; subst e
    exact hw2 (sym2_same_left (app_same_edge hRapp h2a hb (head_mem hx2) (head_mem hr1)) h2a.ne)
  have hx1S : x1 ∈ S b₁ w1 := (hRc b₁ w1 h1a).1.2.1 x1 (head_mem hx1)
  have hx2S : x2 ∈ S b₁ w2 := (hRc b₁ w2 h2a).1.2.1 x2 (head_mem hx2)
  have hA1 : x1 ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
    ⟨⟨b₁, w1, h1a, hx1S⟩, p₁, head_mem h₁, hpa x1 ⟨w1, h1a, hx1⟩ hne1⟩
  have hA2 : x2 ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
    ⟨⟨b₁, w2, h2a, hx2S⟩, p₁, head_mem h₁, hpa x2 ⟨w2, h2a, hx2⟩ hne2⟩
  have hyS : y ∈ S b₁ b₂ := hRb.2.1 y hyR
  have hAy : y ∈ attachments G {z | z ∈ P} (ssVerts J S) :=
    ⟨⟨b₁, b₂, hb, hyS⟩, p₂, last_mem h₂, hpy⟩
  rcases hloc' with ⟨t, ht⟩ | ⟨c, d, hcd, hcdS⟩
  · have e1 := ss_N_end hS h1a (ht hA1) hx1S
    have e2 := ss_N_end hS h2a (ht hA2) hx2S
    have htb : t = b₁ := by
      rcases e1 with h | h
      · exact h
      · rcases e2 with h' | h'
        · exact h'
        · exact absurd (h.symm.trans h') hw12
    subst htb
    have := (hRb.2.2.1 y hyR).mp (ht hAy)
    rw [hr1] at this
    exact hyr (Option.some.inj this).symm
  · have e1 := ss_same_edge hS h1a hcd hx1S (hcdS hA1)
    have e2 := ss_same_edge hS h2a hcd hx2S (hcdS hA2)
    exact hw12 (sym2_same_left (e1.trans e2.symm) h1a.ne)

theorem vb {W V : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {J : SimpleGraph W} (hJ : IsThreeConn J) {S : W → W → Set V} {N : W → Set V}
    (hS : IsStripSystem J G S N) {F : Set V} {v : W}
    (hv : ∀ x ∈ attachments G F (ssVerts J S), ∃ u, J.Adj u v ∧ x ∈ S u v)
    {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) (hRapp : IsAppearance J G R)
    {b c : W} (hbc : J.Adj b c) {r : V} (hr : (R b c).head? = some r) {q : V} (hq : q ∈ F)
    (hA : ∀ y ∈ appN J R b, y ≠ r → G.Adj q y) : v = b := by
  obtain ⟨w1, w2, h1a, h2a, hw12, hw1, hw2⟩ := two_nbrs_ne J hJ b c
  obtain ⟨x1, hx1⟩ := head_exists (hRc b w1 h1a).1.1.1
  obtain ⟨x2, hx2⟩ := head_exists (hRc b w2 h2a).1.1.1
  have hne1 : x1 ≠ r := by
    intro e; subst e
    exact hw1 (sym2_same_left (app_same_edge hRapp h1a hbc (head_mem hx1) (head_mem hr)) h1a.ne)
  have hne2 : x2 ≠ r := by
    intro e; subst e
    exact hw2 (sym2_same_left (app_same_edge hRapp h2a hbc (head_mem hx2) (head_mem hr)) h2a.ne)
  have hx1S : x1 ∈ S b w1 := (hRc b w1 h1a).1.2.1 x1 (head_mem hx1)
  have hx2S : x2 ∈ S b w2 := (hRc b w2 h2a).1.2.1 x2 (head_mem hx2)
  obtain ⟨u1, hu1, hx1S'⟩ := hv x1 ⟨⟨b, w1, h1a, hx1S⟩, q, hq, hA x1 ⟨w1, h1a, hx1⟩ hne1⟩
  obtain ⟨u2, hu2, hx2S'⟩ := hv x2 ⟨⟨b, w2, h2a, hx2S⟩, q, hq, hA x2 ⟨w2, h2a, hx2⟩ hne2⟩
  have e1 := ss_same_edge hS h1a hu1 hx1S hx1S'
  have e2 := ss_same_edge hS h2a hu2 hx2S hx2S'
  by_contra hvb
  have f1 : w1 = v := by
    rcases Sym2.eq_iff.mp e1 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h.symm hvb
  have f2 : w2 = v := by
    rcases Sym2.eq_iff.mp e2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h.symm hvb
  exact hw12 (f1.trans f2.symm)

theorem struct58 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    {v : W} (hv : ∀ x ∈ attachments G F (ssVerts J S), ∃ u, J.Adj u v ∧ x ∈ S u v)
    {R : W → W → List V} (hRc : IsChoiceOfRungs J G S N R) {u : W} (huv : J.Adj u v) {x : V}
    (hxX : x ∈ attachments G F (ssVerts J S)) (hxR : x ∈ R u v) (hxN : x ∉ N v)
    {w : W} (hvw : J.Adj v w) (hwu : w ≠ u) {z : V}
    (hzX : z ∈ attachments G F (ssVerts J S)) (hzR : z ∈ R v w) :
    ∃ P : List V, ∃ p₁ p₂ : V, IsInducedPath G P ∧ {y | y ∈ P} = F ∧ P.head? = some p₁ ∧
      P.getLast? = some p₂ ∧
      (∀ y ∈ appN J R v, (R v u).head? ≠ some y → G.Adj p₁ y) ∧
      (∀ q ∈ F, ∀ y ∈ appVerts J R, (R v u).head? ≠ some y → G.Adj q y →
        (q = p₁ ∧ y ∈ appN J R v) ∨ (q = p₂ ∧ y ∈ R v u)) := by
  have hRapp := (happ R hRc).1
  have hRnd := (happ R hRc).2
  have hsub := choice_app_sub (fun u v h => (hRc u v h).1)
  have hxA : x ∈ attachments G F (appVerts J R) := ⟨⟨u, v, huv, hxR⟩, hxX.2⟩
  have hzA : z ∈ attachments G F (appVerts J R) := ⟨⟨v, w, hvw, hzR⟩, hzX.2⟩
  have hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G F (appVerts J R)) := by
    rintro (⟨t, ht⟩ | ⟨a, b, hab, hsub'⟩)
    · obtain ⟨s1, hts1, hh1⟩ := ht hxA
      have e1 := app_same_edge hRapp huv hts1 hxR (head_mem hh1)
      rcases Sym2.eq_iff.mp e1 with ⟨rfl, -⟩ | ⟨-, rfl⟩
      · obtain ⟨s2, hts2, hh2⟩ := ht hzA
        have e2 := app_same_edge hRapp hvw hts2 hzR (head_mem hh2)
        rcases Sym2.eq_iff.mp e2 with ⟨h, -⟩ | ⟨-, h⟩
        · exact huv.ne h.symm
        · exact hwu h
      · exact hxN (rung_head_N hRc hts1 hh1)
    · have e1 := app_same_edge hRapp huv hab hxR (hsub' hxA)
      have e2 := app_same_edge hRapp hvw hab hzR (hsub' hzA)
      have e := e1.trans e2.symm
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
      · exact huv.ne h
      · exact hwu h.symm
  obtain ⟨P, hP, hPF, p₁, p₂, h₁, h₂, hout⟩ := SPGT.S58.crst_5_8 G hG J hJ R hRapp F hFc
    (fun f hf hfa => hFd f hf (hsub hfa)) hnl (fun f hf hmaj => hsat f hf R hRc hmaj.2)
  have hp1F : p₁ ∈ F := hPF p₁ (head_mem h₁)
  have hp2F : p₂ ∈ F := hPF p₂ (last_mem h₂)
  rcases hout with ⟨c₁, c₂, hc₁, hc₂, hnb, hd₁, hd₂, hoth⟩ | ⟨b₁, b₂, r₁, r₂, hb, hr1, hr2, hcase⟩
  · exact absurd (SPGT.S58.outcome1_enlargement G hG J hJ R hRapp hRnd P hP
      (fun z hz hza => hFd z (hPF z hz) (hsub hza)) p₁ p₂ h₁ h₂ c₁ c₂ hc₁ hc₂ hnb hd₁ hd₂ hoth) hnoE
  have hr2' : (R b₂ b₁).head? = some r₂ := by
    rw [(hRc b₁ b₂ hb).2, List.head?_reverse]; exact hr2
  rcases hcase with ⟨hpa, ⟨y, hyR, hyr, hpy⟩, hothers⟩ | ⟨hpa, hpb, -, -⟩ |
      ⟨heq, hp, -, -⟩ | ⟨-, hpa, hpb, -, -⟩
  · have hvb := vb hJ hS hv hRc hRapp hb hr1 hp1F hpa
    subst hvb
    have hFP := a_full hJ hS hmin hRc hRapp hP hPF h₁ h₂ hb hr1 hpa hyR hyr hpy
    obtain ⟨q, hqF, hqx⟩ := hxX.2
    have hqP : q ∈ P := by
      have : q ∈ ({y | y ∈ P} : Set V) := hFP ▸ hqF
      exact this
    have hxr : x ≠ r₁ := by
      intro e; subst e; exact hxN (rung_head_N hRc hb hr1)
    rcases hothers q hqP x ⟨u, v, huv, hxR⟩ hxr hqx with ⟨-, hxN'⟩ | ⟨-, hxR'⟩
    · exact absurd (appN_sub_N hRc hxN') hxN
    · have e := app_same_edge hRapp hb huv hxR' hxR
      have hb2 : b₂ = u := by
        rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h.symm huv.ne
        · exact h
      subst hb2
      refine ⟨P, p₁, p₂, hP, hFP, h₁, h₂, ?_, ?_⟩
      · intro y hy hne
        exact hpa y hy (fun e => hne (e ▸ hr1))
      · intro q hq y hy hne hadj
        have hqP : q ∈ P := by
          have : q ∈ ({y | y ∈ P} : Set V) := hFP ▸ hq
          exact this
        exact hothers q hqP y hy (fun e => hne (e ▸ hr1)) hadj
  · exact absurd ((vb hJ hS hv hRc hRapp hb hr1 hp1F hpa).symm.trans
      (vb hJ hS hv hRc hRapp hb.symm hr2' hp2F hpb)) hb.ne
  · subst heq
    have h1 := vb hJ hS hv hRc hRapp hb hr1 hp1F (fun y hy hyr => hp y (Or.inl hy) hyr (by
      intro e; subst e
      exact appN_not_on hRapp hb hr1 hy hyr (last_mem hr2)))
    have h2 := vb hJ hS hv hRc hRapp hb.symm hr2' hp1F (fun y hy hyr => hp y (Or.inr hy) (by
      intro e; subst e
      apply appN_not_on hRapp hb.symm hr2' hy hyr
      rw [(hRc b₁ b₂ hb).2]
      exact List.mem_reverse.mpr (head_mem hr1)) hyr)
    exact absurd (h1.symm.trans h2) hb.ne
  · exact absurd ((vb hJ hS hv hRc hRapp hb hr1 hp1F hpa).symm.trans
      (vb hJ hS hv hRc hRapp hb.symm hr2' hp2F hpb)) hb.ne

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem rung_build {W V : Type*} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}
    {u v : W} (huv : u ≠ v) {L : List V} (hL : IsRung G S N u v L) {F : Set V}
    (hFd : ∀ f ∈ F, f ∉ S u v) (hFNu : ∀ f ∈ F, f ∉ N u) (hFNv : ∀ f ∈ F, f ∉ N v)
    {P : List V} (hP : IsInducedPath G P) (hPF : {y | y ∈ P} = F) {p₁ p₂ : V}
    (h₁ : P.head? = some p₁) (h₂ : P.getLast? = some p₂)
    (hq : ∀ q ∈ F, ∀ y ∈ L, L.getLast? ≠ some y → G.Adj q y → q = p₂)
    {x : V} (hxL : x ∈ L) (hxl : L.getLast? ≠ some x) (hpx : G.Adj p₂ x) :
    ∃ Q, IsRung G (fun a b => S a b ∪ {y | y ∈ F ∧ s(a, b) = s(u, v)})
      (fun a => N a ∪ {y | y = p₁ ∧ a = v}) u v Q ∧ ∀ f ∈ F, f ∈ Q := by
  classical
  have hLp := hL.1
  have hnd := hLp.2.1
  have hmemP : ∀ f, f ∈ P ↔ f ∈ F := fun f => Set.ext_iff.mp hPF f
  have hp1F : p₁ ∈ F := (hmemP p₁).mp (head_mem h₁)
  have hlen : 0 < L.length := List.length_pos_of_mem hxL
  obtain ⟨ix, hix, hxe⟩ := exists_index hxL
  have hlast : L.getLast? = some L[L.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have hix' : ix < L.length - 1 := by
    by_contra h
    obtain rfl : ix = L.length - 1 := by omega
    exact hxl (hlast.trans (congrArg some hxe))
  obtain ⟨j, hj, hpj, hjmin⟩ := exists_min_idx L (fun y => G.Adj p₂ y)
    ⟨ix, hix, by show G.Adj p₂ L[ix]; rw [hxe]; exact hpx⟩
  have hjx : j ≤ ix := by
    by_contra h
    exact hjmin ix hix (by omega) (by show G.Adj p₂ L[ix]; rw [hxe]; exact hpx)
  have hpj' : G.Adj p₂ L[j] := hpj
  set A := L.take (j+1) with hA
  have hAp : IsInducedPath G A := ip_take hLp (by omega)
  have hBp : IsInducedPath G P.reverse := ip_reverse hP
  have hAL : ∀ a ∈ A, a ∈ L := fun a ha => List.mem_of_mem_take ha
  have hAidx : ∀ a ∈ A, ∃ i, ∃ hi : i < L.length, i ≤ j ∧ L[i] = a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hi' := hi
    rw [List.length_take] at hi'
    exact ⟨i, by omega, by omega, List.getElem_take.symm⟩
  have hAnl : ∀ a ∈ A, L.getLast? ≠ some a := by
    intro a ha he
    obtain ⟨i, hi, hij, rfl⟩ := hAidx a ha
    rw [hlast] at he
    have := idx_inj hnd (by omega) hi (Option.some_inj.mp he)
    omega
  have hAlast : A.getLast? = some L[j] := by
    rw [hA, List.getLast?_take]
    simp [List.getElem?_eq_getElem hj]
  have hBhead : P.reverse.head? = some p₂ := by rw [List.head?_reverse]; exact h₂
  have hdisj : ∀ a ∈ A, a ∉ P.reverse := by
    intro a ha hb
    exact hFd a ((hmemP a).mp (List.mem_reverse.mp hb)) (hL.2.1 a (hAL a ha))
  have hcross : ∀ a ∈ A, ∀ b ∈ P.reverse,
      (G.Adj a b ↔ A.getLast? = some a ∧ P.reverse.head? = some b) := by
    intro a ha b hb
    rw [hAlast, hBhead]
    have hbF : b ∈ F := (hmemP b).mp (List.mem_reverse.mp hb)
    constructor
    · intro hab
      have hb2 := hq b hbF a (hAL a ha) (hAnl a ha) hab.symm
      obtain ⟨i, hi, hij, rfl⟩ := hAidx a ha
      have hij' : i = j := by
        by_contra hne
        exact hjmin i hi (by omega) (hb2 ▸ hab.symm)
      subst hij'
      exact ⟨rfl, by rw [hb2]⟩
    · rintro ⟨h1, h2⟩
      obtain rfl := Option.some_inj.mp h1
      obtain rfl := Option.some_inj.mp h2
      exact hpj'.symm
  have hQp : IsInducedPath G (A ++ P.reverse) := ip_append P.reverse A hAp hBp hdisj hcross
  have hQhead : (A ++ P.reverse).head? = L.head? := by
    rw [List.head?_append, hA, List.head?_take]
    obtain ⟨y, hy⟩ := head_exists hLp.1
    simp [hy]
  have hQlast : (A ++ P.reverse).getLast? = some p₁ := by
    rw [List.getLast?_append, List.getLast?_reverse, h₁]; rfl
  refine ⟨A ++ P.reverse, ⟨hQp, ?_, ?_, ?_⟩, ?_⟩
  · intro z hz
    show z ∈ S u v ∪ {y | y ∈ F ∧ s(u, v) = s(u, v)}
    rcases List.mem_append.mp hz with hz | hz
    · exact Or.inl (hL.2.1 z (hAL z hz))
    · exact Or.inr ⟨(hmemP z).mp (List.mem_reverse.mp hz), rfl⟩
  · intro z hz
    show z ∈ N u ∪ {y | y = p₁ ∧ u = v} ↔ _
    rw [hQhead]
    have e : z ∈ N u ∪ {y | y = p₁ ∧ u = v} ↔ z ∈ N u := by
      constructor
      · rintro (h | ⟨-, h⟩)
        · exact h
        · exact absurd h huv
      · exact Or.inl
    rw [e]
    rcases List.mem_append.mp hz with hz | hz
    · exact hL.2.2.1 z (hAL z hz)
    · have hzF := (hmemP z).mp (List.mem_reverse.mp hz)
      exact ⟨fun h => absurd h (hFNu z hzF), fun h => absurd (hL.2.1 z (head_mem h)) (hFd z hzF)⟩
  · intro z hz
    show z ∈ N v ∪ {y | y = p₁ ∧ v = v} ↔ _
    rw [hQlast]
    rcases List.mem_append.mp hz with hz | hz
    · have hzS := hL.2.1 z (hAL z hz)
      have hzp : z ≠ p₁ := fun e => hFd p₁ hp1F (e ▸ hzS)
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact absurd ((hL.2.2.2 z (hAL z hz)).mp h) (hAnl z hz)
        · exact absurd h hzp
      · intro h; exact absurd (Option.some_inj.mp h).symm hzp
    · have hzF := (hmemP z).mp (List.mem_reverse.mp hz)
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact absurd h (hFNv z hzF)
        · rw [h]
      · intro h; exact Or.inr ⟨(Option.some_inj.mp h).symm, rfl⟩
  · exact fun f hf => List.mem_append_right _ (List.mem_reverse.mpr ((hmemP f).mpr hf))

end S58l

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58l

theorem claim2 {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    (hX : ¬ IsLocal J S N (attachments G F (ssVerts J S))) :
    ¬ ∃ v, ∀ x ∈ attachments G F (ssVerts J S), ∃ u, J.Adj u v ∧ x ∈ S u v := by
  rintro ⟨v, hv⟩
  have hS := hmax.1
  have hFN : ∀ f ∈ F, ∀ a, f ∉ N a := by
    intro f hf a h
    obtain ⟨c, hac, hc⟩ := hS.2.2.1 a f h
    exact hFd f hf ⟨a, c, hac, hc⟩
  have step1 : ∃ u, J.Adj u v ∧ ∃ x ∈ attachments G F (ssVerts J S), x ∈ S u v ∧ x ∉ N v := by
    by_contra h
    apply hX; left; refine ⟨v, fun x hx => ?_⟩
    obtain ⟨u, huv, hxS⟩ := hv x hx
    by_contra hxN
    exact h ⟨u, huv, x, hx, hxS, hxN⟩
  obtain ⟨u, huv, x, hxX, hxS, hxN⟩ := step1
  have step2 : ∃ u', J.Adj u' v ∧ u' ≠ u ∧ ∃ x' ∈ attachments G F (ssVerts J S), x' ∈ S u' v := by
    by_contra h
    apply hX; right; refine ⟨u, v, huv, fun y hy => ?_⟩
    obtain ⟨u'', hu'', hyS⟩ := hv y hy
    by_cases e : u'' = u
    · subst e; exact hyS
    · exact absurd ⟨u'', hu'', e, y, hy, hyS⟩ h
  obtain ⟨u', hu'v, hu'u, x', hx'X, hx'S⟩ := step2
  obtain ⟨Rs, hRs, -⟩ := hS.2.2.2.2.2.2
  obtain ⟨Qx, hQx, hxQ⟩ := hS.2.2.2.1 u v huv x hxS
  obtain ⟨R1, hR1, hR1uv, -⟩ := choice_update hS (R := Rs) (fun a b h => hRs a b h) huv hQx
  have hx'S' : x' ∈ S v u' := by rw [← hS.1 u' v hu'v]; exact hx'S
  obtain ⟨Qx', hQx', hx'Q⟩ := hS.2.2.2.1 v u' hu'v.symm x' hx'S'
  obtain ⟨R0, hR0, hR0vu', hR0o⟩ := choice_update hS hR1 hu'v.symm hQx'
  have hne1 : s(u, v) ≠ s(v, u') := by
    intro e
    rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
    · exact huv.ne h
    · exact hu'u h.symm
  have hxR0 : x ∈ R0 u v := by rw [hR0o u v hne1, hR1uv]; exact hxQ
  have hx'R0 : x' ∈ R0 v u' := by rw [hR0vu']; exact hx'Q
  obtain ⟨P, p₁, p₂, hP, hPF, h₁, h₂, hi, hii⟩ := struct58 G hG J hJ S N hS hnoE happ F hFc hFd
    hsat hmin hv hR0 huv hxX hxR0 hxN hu'v.symm hu'u hx'X hx'R0
  have hmemP : ∀ f, f ∈ P ↔ f ∈ F := fun f => Set.ext_iff.mp hPF f
  have hp1F : p₁ ∈ F := (hmemP p₁).mp (head_mem h₁)
  have hRvu : R0 v u = (R0 u v).reverse := (hR0 u v huv).2
  have hq : ∀ q ∈ F, ∀ y ∈ R0 u v, (R0 u v).getLast? ≠ some y → G.Adj q y → q = p₂ := by
    intro q hqF y hy hyl hqy
    have hne : (R0 v u).head? ≠ some y := by rw [hRvu, List.head?_reverse]; exact hyl
    rcases hii q hqF y ⟨u, v, huv, hy⟩ hne hqy with ⟨-, hyN⟩ | ⟨h, -⟩
    · exact absurd (((hR0 u v huv).1.2.2.2 y hy).mp (appN_sub_N hR0 hyN)) hyl
    · exact h
  have hxl : (R0 u v).getLast? ≠ some x := fun h => hxN (((hR0 u v huv).1.2.2.2 x hxR0).mpr h)
  obtain ⟨q0, hq0F, hq0x⟩ := hxX.2
  have hpx : G.Adj p₂ x := (hq q0 hq0F x hxR0 hxl hq0x) ▸ hq0x
  obtain ⟨Q, hQ, hFQ⟩ := rung_build huv.ne (hR0 u v huv).1 (F := F)
    (fun f hf h => hFd f hf ⟨u, v, huv, h⟩) (fun f hf => hFN f hf u) (fun f hf => hFN f hf v)
    hP hPF h₁ h₂ hq hxR0 hxl hpx
  have hRapp0 := (happ R0 hR0).1
  have at_w : ∀ w, J.Adj v w → w ≠ u → ∀ Qw, IsRung G S N v w Qw →
      ∃ R2 : W → W → List V, IsChoiceOfRungs J G S N R2 ∧ R2 v w = Qw ∧ R2 v u = R0 v u ∧
        ∃ p₂' : V,
        (∀ y ∈ appN J R2 v, (R2 v u).head? ≠ some y → G.Adj p₁ y) ∧
        (∀ q ∈ F, ∀ y ∈ appVerts J R2, (R2 v u).head? ≠ some y → G.Adj q y →
          (q = p₁ ∧ y ∈ appN J R2 v) ∨ (q = p₂' ∧ y ∈ R2 v u)) := by
    intro w hvw hwu Qw hQw
    obtain ⟨w2, hvw2, hw2u, hw2w⟩ := nbr_ne2 J hJ v u w
    obtain ⟨y2, hy2⟩ := head_exists (hR0 v w2 hvw2).1.1.1
    have hy2ne : (R0 v u).head? ≠ some y2 := by
      intro e
      exact hw2u (sym2_same_left (app_same_edge hRapp0 hvw2 huv.symm (head_mem hy2) (head_mem e))
        hvw2.ne)
    have hp1y2 : G.Adj p₁ y2 := hi y2 ⟨w2, hvw2, hy2⟩ hy2ne
    have hy2S : y2 ∈ S v w2 := (hR0 v w2 hvw2).1.2.1 y2 (head_mem hy2)
    have hy2X : y2 ∈ attachments G F (ssVerts J S) := ⟨⟨v, w2, hvw2, hy2S⟩, p₁, hp1F, hp1y2⟩
    obtain ⟨R2, hR2, hR2vw, hR2o⟩ := choice_update hS hR0 hvw hQw
    have e1 : s(u, v) ≠ s(v, w) := by
      intro e
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
      · exact huv.ne h
      · exact hwu h.symm
    have e2 : s(v, u) ≠ s(v, w) := by rw [Sym2.eq_swap]; exact e1
    have e3 : s(v, w2) ≠ s(v, w) := fun e => hw2w (sym2_same_left e hvw2.ne)
    have hR2uv : R2 u v = R0 u v := hR2o u v e1
    have hR2vu : R2 v u = R0 v u := hR2o v u e2
    have hR2vw2 : R2 v w2 = R0 v w2 := hR2o v w2 e3
    obtain ⟨P', q₁, q₂, hP', hP'F, h₁', h₂', hi', hii'⟩ := struct58 G hG J hJ S N hS hnoE happ F hFc
      hFd hsat hmin hv hR2 huv hxX (by rw [hR2uv]; exact hxR0) hxN hvw2 hw2u hy2X
      (by rw [hR2vw2]; exact head_mem hy2)
    have hq1F : q₁ ∈ F := (Set.ext_iff.mp hP'F q₁).mp (head_mem h₁')
    have hq1y2 : G.Adj q₁ y2 :=
      hi' y2 ⟨w2, hvw2, by rw [hR2vw2]; exact hy2⟩ (by rw [hR2vu]; exact hy2ne)
    have hq1 : q₁ = p₁ := by
      rcases hii q₁ hq1F y2 ⟨v, w2, hvw2, head_mem hy2⟩ hy2ne hq1y2 with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exfalso
        exact hw2u (sym2_same_left (app_same_edge hRapp0 hvw2 huv.symm (head_mem hy2) h) hvw2.ne)
    rw [hq1] at hi' hii'
    exact ⟨R2, hR2, hR2vw, hR2vu, q₂, hi', hii'⟩
  have hv' : ∀ w, J.Adj v w → w ≠ u → ∀ f ∈ F, ∀ z ∈ S v w, (G.Adj f z ↔ f = p₁ ∧ z ∈ N v) := by
    intro w hvw hwu f hf z hz
    obtain ⟨Qz, hQz, hzQ⟩ := hS.2.2.2.1 v w hvw z hz
    obtain ⟨R2, hR2, hR2vw, hR2vu, p₂', hi2, hii2⟩ := at_w w hvw hwu Qz hQz
    have hRapp2 := (happ R2 hR2).1
    have hzR2 : z ∈ R2 v w := by rw [hR2vw]; exact hzQ
    have hzne : (R2 v u).head? ≠ some z := by
      intro e
      exact hwu (sym2_same_left (app_same_edge hRapp2 hvw huv.symm hzR2 (head_mem e)) hvw.ne)
    constructor
    · intro hfz
      rcases hii2 f hf z ⟨v, w, hvw, hzR2⟩ hzne hfz with ⟨h, hzN⟩ | ⟨-, h⟩
      · exact ⟨h, appN_sub_N hR2 hzN⟩
      · exact absurd (app_same_edge hRapp2 hvw huv.symm hzR2 h)
          (fun e => hwu (sym2_same_left e hvw.ne))
    · rintro ⟨rfl, hzN⟩
      have hzh : Qz.head? = some z := (hQz.2.2.1 z hzQ).mp hzN
      exact hi2 z ⟨w, hvw, by rw [hR2vw]; exact hzh⟩ hzne
  have hdisj : ∀ w y, J.Adj w y → u ≠ w → u ≠ y → v ≠ w → v ≠ y →
      ∀ f ∈ F, ∀ z ∈ S w y, ¬ G.Adj f z := by
    intro w y hwy _ _ hvw hvy f hf z hz hfz
    obtain ⟨t, htv, hzt⟩ := hv z ⟨⟨w, y, hwy, hz⟩, f, hf, hfz⟩
    have e := ss_same_edge hS hwy htv hz hzt
    rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h, -⟩
    · exact hvy h.symm
    · exact hvw h.symm
  have hu : ∀ w, J.Adj u w → w ≠ v → ∀ f ∈ F, ∀ z ∈ S u w, ¬ G.Adj f z := by
    intro w huw hwv f hf z hz hfz
    obtain ⟨t, htv, hzt⟩ := hv z ⟨⟨u, w, huw, hz⟩, f, hf, hfz⟩
    have e := ss_same_edge hS huw htv hz hzt
    rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h, -⟩
    · exact hwv h
    · exact huv.ne h
  exact extend_strip hS huv F p₁ hp1F hFd (fun f hf => ⟨Q, hQ, hFQ f hf⟩) hdisj hu hv' hmax

end S58l
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hmax : IsMaximalSS J G S N)
    (hnoE : ¬ EnlargementAppearsNondeg J G)
    (hK4 : IsK4Graph J → IsNondegenerateSS J G S N)
    (happ : ∀ R, IsChoiceOfRungs J G S N R → IsAppearance J G R ∧ (IsK4Graph J → ¬ IsDegenerateApp J R))
    (F : Set V) (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ ssVerts J S)
    (hsat : ∀ f ∈ F, ∀ R, IsChoiceOfRungs J G S N R → ¬ Saturates J (appS R) (appN J R) {x | G.Adj f x})
    (hmin : ∀ F' ⊆ F, F' ≠ F → IsConnectedSet G F' → IsLocal J S N (attachments G F' (ssVerts J S)))
    (hX : ¬ IsLocal J S N (attachments G F (ssVerts J S))) :
    ¬ ∃ v, ∀ x ∈ attachments G F (ssVerts J S), ∃ u, J.Adj u v ∧ x ∈ S u v :=
  S58l.claim2 G hG J hJ S N hmax hnoE happ F hFc hFd hsat hmin hX
