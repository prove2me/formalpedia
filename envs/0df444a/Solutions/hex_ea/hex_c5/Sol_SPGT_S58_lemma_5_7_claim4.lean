-- Prove2me | solution 1 for SPGT.S58.lemma_5_7_claim4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:33:50.721425+00:00
-- url     : https://prove2.me/submissions/ea4e8a14-7e3e-4abf-8ebd-1e4c6359372a

import Mathlib
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_03.hex_bd.Def_StrongPerfectGraph_LineGraph_IsSubdivision
import Theorems.hex_4c.hex_95.Thm_SPGT_S58_subdiv_sep
open StrongPerfectGraph.LineGraph SPGT
namespace S58hA
theorem mem_tel {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p ↔ ∃ (i : ℕ) (h : i + 1 < p.length), e = s(p[i], p[i + 1]) := by
  unfold trackEdgeList
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_zip, List.length_tail] at hi
    refine ⟨i, by omega, ?_⟩
    simp [List.getElem_zip]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(p[i], p[i + 1]), ?_, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simp; omega, ?_⟩
    simp [List.getElem_zip]
theorem tel_length {U : Type*} (p : List U) : (trackEdgeList p).length = p.length - 1 := by
  simp [trackEdgeList]
theorem tel_getElem {U : Type*} (p : List U) (i : ℕ) (h : i < (trackEdgeList p).length) :
    (trackEdgeList p)[i] = s(p[i]'(by rw [tel_length] at h; omega), p[i + 1]'(by rw [tel_length] at h; omega)) := by
  simp [trackEdgeList, List.getElem_zip]
theorem tel_head {U : Type*} (p : List U) (h : 2 ≤ p.length) :
    (trackEdgeList p).head? = some s(p[0], p[1]) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [tel_length]; omega), tel_getElem]
theorem tel_last {U : Type*} (p : List U) (h : 2 ≤ p.length) :
    (trackEdgeList p).getLast? = some s(p[p.length - 2], p[p.length - 1]) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by rw [tel_length]; omega), tel_getElem]
  simp only [tel_length]
  congr 3; omega
theorem mem_tel_inner {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ (trackEdgeList p).tail.dropLast ↔
      ∃ (i : ℕ) (h : i + 2 < p.length), 0 < i ∧ e = s(p[i], p[i + 1]) := by
  rw [List.mem_iff_getElem]
  simp only [List.length_dropLast, List.length_tail, tel_length, List.getElem_dropLast,
    List.getElem_tail]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [tel_getElem]
  · rintro ⟨i, hi, h0, rfl⟩
    refine ⟨i - 1, by omega, ?_⟩
    rw [tel_getElem]
    congr 2 <;> congr 1 <;> omega
theorem mem_tel_rev {U : Type*} (p : List U) (e : Sym2 U) :
    e ∈ trackEdgeList p.reverse ↔ e ∈ trackEdgeList p := by
  rw [mem_tel, mem_tel]
  simp only [List.length_reverse, List.getElem_reverse]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 2 <;> congr 1 <;> omega
  · rintro ⟨i, hi, rfl⟩
    refine ⟨p.length - 1 - (i + 1), by omega, ?_⟩
    rw [Sym2.eq_swap]; congr 2 <;> congr 1 <;> omega
theorem zmod2_ne {a b : ZMod 2} (h : a ≠ b) : b = a + 1 := by
  revert a b; decide
theorem zmod2_three {a b c : ZMod 2} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) : False := by
  revert a b c; decide
theorem col_chain {U : Type*} (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (p : List U) (hp : p.IsChain H.Adj) :
    ∀ i (hi : i < p.length), col p[i] = col (p[0]'(by omega)) + i := by
  intro i hi
  induction i with
  | zero => simp
  | succ n ih =>
    have h := List.isChain_iff_getElem.mp hp n hi
    rw [zmod2_ne (hcol _ _ h), ih (by omega)]
    push_cast; ring
theorem rtg_track {U : Type*} (R : U → U → Prop) (hsymm : ∀ a b, R a b → R b a)
    (hirr : ∀ a, ¬ R a a) {x y : U} (h : Relation.ReflTransGen R x y) :
    ∃ q : List U, q.Nodup ∧ q.IsChain R ∧ q.head? = some x ∧ q.getLast? = some y := by
  classical
  let G' := SimpleGraph.fromRel R
  have hr : G'.Reachable x y := by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      show (SimpleGraph.fromRel R).Adj b c
      rw [SimpleGraph.fromRel_adj]
      exact ⟨fun e => hirr b (e ▸ hbc), Or.inl hbc⟩
  obtain ⟨w⟩ := hr
  refine ⟨w.bypass.support, w.bypass_isPath.support_nodup, ?_, ?_, ?_⟩
  · exact List.IsChain.imp (fun a b hab => by
      rw [SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h
      exacts [h, hsymm _ _ h]) w.bypass.isChain_adj_support
  · rw [List.head?_eq_some_head w.bypass.support_ne_nil, w.bypass.head_support]
  · rw [List.getLast?_eq_some_getLast w.bypass.support_ne_nil, w.bypass.getLast_support]
theorem sym2_of {α : Type*} {a b u v : α} (hne : a ≠ b) (ha : a = u ∨ a = v) (hb : b = u ∨ b = v) :
    s(a, b) = s(u, v) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hne
section
variable {W U : Type*} {J : SimpleGraph W} {H : SimpleGraph U} {φ : W → U}
  {P : W → W → List U} (hS : IsSubdivisionVia J H φ P)
include hS
theorem nodupP {u v : W} (huv : J.Adj u v) : (P u v).Nodup := (hS.2.1 u v huv).1.2.1
theorem chainP {u v : W} (huv : J.Adj u v) : (P u v).IsChain H.Adj := (hS.2.1 u v huv).1.2.2
theorem headP {u v : W} (huv : J.Adj u v) : (P u v)[0]? = some (φ u) := by
  rw [← List.head?_eq_getElem?]; exact (hS.2.1 u v huv).2.1
theorem lastP {u v : W} (huv : J.Adj u v) : (P u v)[(P u v).length - 1]? = some (φ v) := by
  rw [← List.getLast?_eq_getElem?]; exact (hS.2.1 u v huv).2.2.1
theorem revP {u v : W} (huv : J.Adj u v) : P v u = (P u v).reverse := (hS.2.1 u v huv).2.2.2.1
theorem lenP {u v : W} (huv : J.Adj u v) : 2 ≤ (P u v).length := by
  have h1 := headP hS huv
  have h2 := lastP hS huv
  by_contra h
  have hne : (P u v).length ≠ 0 := by
    intro h0; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
  rw [show (P u v).length - 1 = 0 by omega, h1] at h2
  exact huv.ne (hS.1 (Option.some_inj.mp h2))
theorem inner_not_range {u v : W} (huv : J.Adj u v) {i : ℕ} (h0 : 0 < i)
    (hi : i + 1 < (P u v).length) : (P u v)[i] ∉ Set.range φ := by
  apply (hS.2.1 u v huv).2.2.2.2
  rw [List.mem_iff_getElem]
  refine ⟨i - 1, by simp; omega, ?_⟩
  simp only [List.getElem_dropLast, List.getElem_tail]
  congr 1; omega
theorem range_of_end {u v : W} (huv : J.Adj u v) {i : ℕ} (hi : i < (P u v).length)
    (h : i = 0 ∨ i + 1 = (P u v).length) :
    (P u v)[i] = φ u ∧ i = 0 ∨ (P u v)[i] = φ v ∧ i + 1 = (P u v).length := by
  rcases h with h | h
  · left; refine ⟨?_, h⟩
    have := headP hS huv
    rw [List.getElem?_eq_getElem (by omega)] at this
    subst h; exact Option.some_inj.mp this
  · right; refine ⟨?_, h⟩
    have := lastP hS huv
    rw [List.getElem?_eq_getElem (by omega)] at this
    have e : (P u v).length - 1 = i := by omega
    simp only [e] at this; exact Option.some_inj.mp this
theorem common_range {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x) (hne : s(u, v) ≠ s(w, x))
    {z : U} (hz : z ∈ P u v) (hz' : z ∈ P w x) : z ∈ Set.range φ := by
  by_contra hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
  have h0 : i ≠ 0 := by
    intro h; subst h
    rcases range_of_end hS huv hi (Or.inl rfl) with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hr ⟨_, h.symm⟩
  have h1 : i + 1 ≠ (P u v).length := by
    intro h
    rcases range_of_end hS huv hi (Or.inr h) with ⟨h, -⟩ | ⟨h, -⟩ <;> exact hr ⟨_, h.symm⟩
  apply hS.2.2.1 u v w x huv hwx hne _ _ hz'
  rw [List.mem_iff_getElem]
  refine ⟨i - 1, by simp; omega, ?_⟩
  simp only [List.getElem_dropLast, List.getElem_tail]
  congr 1; omega
theorem phi_mem {u v a : W} (huv : J.Adj u v) (h : φ a ∈ P u v) : a = u ∨ a = v := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
  by_cases hend : i = 0 ∨ i + 1 = (P u v).length
  · rcases range_of_end hS huv hi hend with ⟨h1, -⟩ | ⟨h1, -⟩
    · left; exact hS.1 (he.symm.trans h1)
    · right; exact hS.1 (he.symm.trans h1)
  · push Not at hend
    exact absurd ⟨a, he.symm⟩ (inner_not_range hS huv (by omega) (by omega))
theorem edge_track {a b : U} (hab : H.Adj a b) : ∃ w x, J.Adj w x ∧ ∃ (i : ℕ) (h : i + 1 < (P w x).length),
    (P w x)[i] = a ∧ (P w x)[i + 1] = b := by
  obtain ⟨w, x, hwx, hm⟩ := hS.2.2.2.2 a b hab
  obtain ⟨i, hi, he⟩ := (mem_tel _ _).mp hm
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨w, x, hwx, i, hi, h1.symm, h2.symm⟩
  · refine ⟨x, w, hwx.symm, (P w x).length - 2 - i, ?_, ?_, ?_⟩
    · rw [revP hS hwx, List.length_reverse]; omega
    · simp only [revP hS hwx, List.getElem_reverse]; rw [h1]; congr 1; omega
    · simp only [revP hS hwx, List.getElem_reverse]; rw [h2]; congr 1; omega
theorem adj_common {a b : U} (hab : H.Adj a b) : ∃ u v, J.Adj u v ∧ a ∈ P u v ∧ b ∈ P u v := by
  obtain ⟨w, x, hwx, i, hi, ha, hb⟩ := edge_track hS hab
  exact ⟨w, x, hwx, ha ▸ List.getElem_mem _, hb ▸ List.getElem_mem _⟩
theorem adj_consec {u v : W} (huv : J.Adj u v) {a b : U} (hab : H.Adj a b) {i k : ℕ}
    (hi : i < (P u v).length) (hk : k < (P u v).length) (ha : (P u v)[i] = a) (hb : (P u v)[k] = b) :
    i + 1 = k ∨ k + 1 = i := by
  obtain ⟨w, x, hwx, j, hj, ha', hb'⟩ := edge_track hS hab
  have nd := nodupP hS huv
  by_cases hs : s(u, v) = s(w, x)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have e1 : i = j := (List.Nodup.getElem_inj_iff nd).mp (ha.trans ha'.symm)
      have e2 : k = j + 1 := (List.Nodup.getElem_inj_iff nd).mp (hb.trans hb'.symm)
      omega
    · simp only [revP hS huv, List.getElem_reverse, List.length_reverse] at ha' hb' hj
      have e1 : i = (P u v).length - 1 - j := (List.Nodup.getElem_inj_iff nd).mp (ha.trans ha'.symm)
      have e2 : k = (P u v).length - 1 - (j + 1) := (List.Nodup.getElem_inj_iff nd).mp (hb.trans hb'.symm)
      omega
  · exfalso
    obtain ⟨a', rfl⟩ := common_range hS huv hwx hs (ha ▸ List.getElem_mem _) (ha' ▸ List.getElem_mem _)
    obtain ⟨b', rfl⟩ := common_range hS huv hwx hs (hb ▸ List.getElem_mem _) (hb' ▸ List.getElem_mem _)
    have h1 := phi_mem hS huv (ha ▸ List.getElem_mem _)
    have h2 := phi_mem hS hwx (ha' ▸ List.getElem_mem _)
    have h3 := phi_mem hS huv (hb ▸ List.getElem_mem _)
    have h4 := phi_mem hS hwx (hb' ▸ List.getElem_mem _)
    have hne : a' ≠ b' := fun e => hab.ne (by rw [e])
    exact hs ((sym2_of hne h1 h3).symm.trans (sym2_of hne h2 h4))
theorem tracks_same {u v w x : W} (huv : J.Adj u v) (hs : s(u, v) = s(w, x)) (e : Sym2 U) :
    e ∈ trackEdges (P w x) ↔ e ∈ trackEdges (P u v) := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · show e ∈ trackEdgeList (P v u) ↔ e ∈ trackEdgeList (P u v)
    rw [revP hS huv, mem_tel_rev]
theorem on_branch (hdeg : ∀ w, ∃ x, J.Adj w x) (z : U) : ∃ u v, J.Adj u v ∧ z ∈ P u v := by
  rcases hS.2.2.2.1 z with ⟨w, rfl⟩ | h
  · obtain ⟨x, hwx⟩ := hdeg w
    refine ⟨w, x, hwx, ?_⟩
    have := headP hS hwx
    exact List.mem_of_getElem? this
  · exact h
end
theorem conn_of_rtg {U : Type*} (H : SimpleGraph U) (z₁ z₂ : U) (x₀ : U) (hx₀ : x₀ ≠ z₁ ∧ x₀ ≠ z₂)
    (h : ∀ x y, x ≠ z₁ ∧ x ≠ z₂ → y ≠ z₁ ∧ y ≠ z₂ →
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ a ≠ z₁ ∧ a ≠ z₂ ∧ b ≠ z₁ ∧ b ≠ z₂) x y) :
    (H.induce ({z₁, z₂} : Set U)ᶜ).Connected := by
  have mem : ∀ a, a ∈ ({z₁, z₂} : Set U)ᶜ ↔ a ≠ z₁ ∧ a ≠ z₂ := by
    intro a; simp
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨x₀, (mem x₀).mpr hx₀⟩⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have hr := h a b ((mem a).mp ha) ((mem b).mp hb)
  revert hb
  induction hr with
  | refl => intro _; rfl
  | @tail c d _ hcd ih =>
    intro _
    have hc : c ∈ ({z₁, z₂} : Set U)ᶜ := (mem c).mpr ⟨hcd.2.1, hcd.2.2.1⟩
    exact (ih hc).trans (SimpleGraph.Adj.reachable (show H.Adj c d from hcd.1))
theorem track_join {U : Type*} (H : SimpleGraph U) (q : List U) (hq : q.Nodup) (hc : q.IsChain H.Adj)
    {c₁ c₂ a₁ a₂ : U} (h1 : q.head? = some a₁) (h2 : q.getLast? = some a₂) (n1 : c₁ ∉ q) (n2 : c₂ ∉ q)
    (h12 : c₁ ≠ c₂) (j1 : H.Adj c₁ a₁) (j2 : H.Adj a₂ c₂) :
    IsTrack H (c₁ :: (q ++ [c₂])) := by
  have hl : 0 < q.length := by
    rcases q with _ | ⟨x, q⟩
    · simp at h1
    · simp
  refine ⟨by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨n1, h12⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨hq, List.nodup_singleton _, ?_⟩
    intro a ha b hb e; simp at hb; subst hb; subst e; exact n2 ha
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hi : i + 1 < q.length + 2 := by simpa using hi
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl] at h1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h2
    have h1 := Option.some_inj.mp h1
    have h2 := Option.some_inj.mp h2
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [List.getElem_append_left hl, h1]; exact j1
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      simp only [List.getElem_cons_succ]
      by_cases hk : k + 1 < q.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hk]
        exact List.isChain_iff_getElem.mp hc k hk
      · have hk' : k + 1 = q.length := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton]
        have : q[k] = a₂ := by rw [← h2]; congr 1; omega
        rw [this]; exact j2
end S58hA
open StrongPerfectGraph.LineGraph SPGT
namespace S58hC
open S58hA
theorem hnoR {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (q : List U) (hqn : q.Nodup) (hqc : q.IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    {c₁ c₂ a₁ a₂ : U} (h1 : q.head? = some a₁) (h2 : q.getLast? = some a₂) (n1 : c₁ ∉ q)
    (n2 : c₂ ∉ q) (h12 : c₁ ≠ c₂) (j1 : H.Adj c₁ a₁) (j2 : H.Adj a₂ c₂) (hx1 : s(c₁, a₁) ∈ X)
    (hx2 : s(a₂, c₂) ∈ X) (hev : Even (q.length + 1)) (h4 : 4 ≤ q.length + 1) : False := by
  have hT := track_join H q hqn (hqc.imp (fun a b h => h.1)) h1 h2 n1 n2 h12 j1 j2
  set T := c₁ :: (q ++ [c₂]) with hTdef
  have hlen : T.length = q.length + 2 := by simp [T]
  have hq0 : 0 < q.length := by
    rcases q with _ | ⟨x, q⟩
    · simp at h1
    · simp
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hq0] at h1
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h2
  have hqa1 := Option.some_inj.mp h1
  have hqa2 := Option.some_inj.mp h2
  have g0 : T[0]'(by omega) = c₁ := rfl
  have gi : ∀ i (hi : i < q.length), T[i + 1]'(by omega) = q[i] := by
    intro i hi; simp [T, List.getElem_append_left hi]
  have gl : T[q.length + 1]'(by omega) = c₂ := by simp [T]
  obtain ⟨h, hh, hhX⟩ := hno T hT
    (by rw [hlen, show q.length + 2 - 1 = q.length + 1 by omega]; exact hev)
    (by rw [hlen]; omega) s(c₁, a₁) s(a₂, c₂)
    (by rw [tel_head T (by omega), g0, gi 0 hq0, hqa1])
    (by
      rw [tel_last T (by omega)]
      have e1 : T[T.length - 2]'(by omega) = T[(q.length - 1) + 1]'(by omega) := by
        congr 1; omega
      have e2 : T[T.length - 1]'(by omega) = T[q.length + 1]'(by omega) := by
        congr 1; omega
      rw [e1, e2, gi _ (by omega), gl, hqa2])
    hx1 hx2
  obtain ⟨i, hi, hi0, rfl⟩ := (mem_tel_inner _ _).mp hh
  have e1 : T[i] = q[i - 1]'(by omega) := by
    have : T[i] = T[(i - 1) + 1]'(by omega) := by congr 1; omega
    rw [this, gi _ (by omega)]
  have e2 : T[i + 1] = q[i]'(by omega) := gi _ (by omega)
  rw [e1, e2] at hhX
  have hc := List.isChain_iff_getElem.mp hqc (i - 1) (by omega)
  have e3 : q[i - 1 + 1]'(by omega) = q[i]'(by omega) := by congr 1; omega
  rw [e3] at hc
  exact hc.2 hhX
theorem two {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    {c : U} (A B : List U) {la lb ya yb : U}
    (nA : (c :: A).Nodup) (nB : (c :: B).Nodup)
    (cA : (c :: A).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    (cB : (c :: B).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    (lA : (c :: A).getLast? = some la) (lB : (c :: B).getLast? = some lb)
    (jA : H.Adj la ya) (jB : H.Adj lb yb) (xA : s(la, ya) ∈ X) (xB : s(lb, yb) ∈ X)
    (dAB : ∀ z ∈ A, z ∉ B) (yaA : ya ∉ c :: A) (yaB : ya ∉ c :: B) (ybA : yb ∉ c :: A)
    (ybB : yb ∉ c :: B) (yab : ya ≠ yb)
    (ev : Even (A.length + B.length)) (h2 : 2 ≤ A.length + B.length) : False := by
  have nA' := List.nodup_cons.mp nA
  have hqn : (A.reverse ++ c :: B).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr nA'.2, nB, ?_⟩
    intro x hx y hy e
    subst e
    rw [List.mem_reverse] at hx
    rcases List.mem_cons.mp hy with h | h
    · subst h; exact nA'.1 hx
    · exact dAB x hx h
  have hqc : (A.reverse ++ c :: B).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X) := by
    refine List.isChain_append.mpr ⟨?_, cB, ?_⟩
    · rw [List.isChain_reverse]
      exact cA.tail.imp (fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩)
    · intro x hx y hy
      rw [List.getLast?_reverse] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      rcases A with _ | ⟨a, A⟩
      · simp at hx
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have := (List.isChain_cons_cons.mp cA).1
        exact ⟨this.1.symm, by rw [Sym2.eq_swap]; exact this.2⟩
  have hq1 : (A.reverse ++ c :: B).head? = some la := by
    rw [show A.reverse ++ c :: B = (c :: A).reverse ++ B by simp, List.head?_append,
      List.head?_reverse, lA]; rfl
  have hq2 : (A.reverse ++ c :: B).getLast? = some lb := by
    rw [List.getLast?_append, lB]; rfl
  refine hnoR H X hno _ hqn hqc hq1 hq2 ?_ ?_ yab jA.symm jB (by rw [Sym2.eq_swap]; exact xA) xB
    ?_ ?_
  · simp only [List.mem_append, List.mem_reverse, not_or]
    exact ⟨fun h => yaA (List.mem_cons_of_mem _ h), yaB⟩
  · simp only [List.mem_append, List.mem_reverse, not_or]
    exact ⟨fun h => ybA (List.mem_cons_of_mem _ h), ybB⟩
  · simp only [List.length_append, List.length_reverse, List.length_cons]
    rw [show A.length + (B.length + 1) + 1 = A.length + B.length + 2 by omega]
    exact ev.add even_two
  · simp only [List.length_append, List.length_reverse, List.length_cons]; omega
theorem tri {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    {c : U} (A B C : List U) {la lb lc ya yb yc : U}
    (nA : (c :: A).Nodup) (nB : (c :: B).Nodup) (nC : (c :: C).Nodup)
    (cA : (c :: A).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    (cB : (c :: B).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    (cC : (c :: C).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    (lA : (c :: A).getLast? = some la) (lB : (c :: B).getLast? = some lb)
    (lC : (c :: C).getLast? = some lc)
    (jA : H.Adj la ya) (jB : H.Adj lb yb) (jC : H.Adj lc yc)
    (xA : s(la, ya) ∈ X) (xB : s(lb, yb) ∈ X) (xC : s(lc, yc) ∈ X)
    (dAB : ∀ z ∈ A, z ∉ B) (dAC : ∀ z ∈ A, z ∉ C) (dBC : ∀ z ∈ B, z ∉ C)
    (yaA : ya ∉ c :: A) (yaB : ya ∉ c :: B) (yaC : ya ∉ c :: C)
    (ybA : yb ∉ c :: A) (ybB : yb ∉ c :: B) (ybC : yb ∉ c :: C)
    (ycA : yc ∉ c :: A) (ycB' : yc ∉ c :: B) (ycC : yc ∉ c :: C)
    (yab : ya ≠ yb) (yac : ya ≠ yc) (ybc : yb ≠ yc)
    (hB : 1 ≤ B.length) (hC : 1 ≤ C.length) : False := by
  have key : (Even (B.length + C.length)) ∨
      (Even (A.length + B.length) ∧ 2 ≤ A.length + B.length) ∨
      (Even (A.length + C.length) ∧ 2 ≤ A.length + C.length) := by
    simp only [Nat.even_iff]; omega
  rcases key with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact two H X hno B C nB nC cB cC lB lC jB jC xB xC dBC ybB ybC ycB' ycC ybc h (by omega)
  · exact two H X hno A B nA nB cA cB lA lB jA jB xA xB dAB yaA yaB ybA ybB yab h h'
  · exact two H X hno A C nA nC cA cC lA lC jA jC xA xC dAC yaA yaC ycA ycC yac h h'
end S58hC
open StrongPerfectGraph.LineGraph SPGT
namespace S58hC
open S58hA
theorem glast {U : Type*} (a b : U) (M : List U) : (a :: (M ++ [b])).getLast? = some b := by
  rw [← List.cons_append, List.getLast?_append]; rfl
def KA {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U)) (e : Fin 3 → Sym2 U) (p q : U) : Prop :=
  (∃ t, p ∈ e t) ∧ (∃ t, q ∈ e t) ∧ p ≠ q ∧ ∃ M : List U, (p :: (M ++ [q])).Nodup ∧
    (p :: (M ++ [q])).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X) ∧ ∀ z ∈ M, ∀ t, z ∉ e t
theorem partner {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    {f : Sym2 U} (hf : f ∈ X) {z : U} (hz : z ∈ f) : ∃ z', f = s(z, z') ∧ H.Adj z z' := by
  obtain ⟨z', rfl⟩ := Sym2.mem_iff_exists.mp hz
  exact ⟨z', rfl, hX hf⟩
theorem KA_symm {U : Type*} {H : SimpleGraph U} {X : Set (Sym2 U)} {e : Fin 3 → Sym2 U} {p q : U}
    (h : KA H X e p q) : KA H X e q p := by
  obtain ⟨hp, hq, hpq, M, hn, hc, hM⟩ := h
  refine ⟨hq, hp, hpq.symm, M.reverse, ?_, ?_, fun z hz => hM z (List.mem_reverse.mp hz)⟩
  · have : q :: (M.reverse ++ [p]) = (p :: (M ++ [q])).reverse := by simp
    rw [this]; exact List.nodup_reverse.mpr hn
  · have : q :: (M.reverse ++ [p]) = (p :: (M ++ [q])).reverse := by simp
    rw [this, List.isChain_reverse]
    exact hc.imp (fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩)
theorem splitL {U : Type*} {Rel : U → U → Prop} (hsym : ∀ a b, Rel a b → Rel b a)
    {C D : List U} {v : U} (hn : (C ++ v :: D).Nodup) (hc : (C ++ v :: D).IsChain Rel) :
    (v :: C.reverse).Nodup ∧ (v :: C.reverse).IsChain Rel ∧ (v :: D).Nodup ∧
      (v :: D).IsChain Rel ∧ ∀ z ∈ C, z ∉ D := by
  obtain ⟨nC, nD, dis⟩ := List.nodup_append.mp hn
  obtain ⟨cC, cD, jn⟩ := List.isChain_append.mp hc
  refine ⟨?_, ?_, nD, cD, fun z hz hz' => dis z hz z (List.mem_cons_of_mem _ hz') rfl⟩
  · have : v :: C.reverse = (C ++ [v]).reverse := by simp
    rw [this, List.nodup_reverse, List.nodup_append]
    exact ⟨nC, List.nodup_singleton _, fun a ha b hb => by
      simp at hb; subst hb; exact dis a ha _ List.mem_cons_self⟩
  · have : v :: C.reverse = (C ++ [v]).reverse := by simp
    rw [this, List.isChain_reverse]
    refine (List.isChain_append.mpr ⟨cC, List.isChain_singleton _, ?_⟩).imp
      (fun a b h => hsym _ _ h)
    intro x hx y hy
    exact jn x hx y (by simpa using hy)
theorem last_split {U : Type*} (T : U → Prop) :
    ∀ l : List U, (∃ z ∈ l, T z) → ∃ A c B, l = A ++ c :: B ∧ T c ∧ ∀ z ∈ B, ¬ T z := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a l ih =>
    intro h
    by_cases h' : ∃ z ∈ l, T z
    · obtain ⟨A, c, B, rfl, hc, hB⟩ := ih h'
      exact ⟨a :: A, c, B, rfl, hc, hB⟩
    · push Not at h'
      obtain ⟨z, hz, hTz⟩ := h
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨[], z, l, rfl, hTz, h'⟩
      · exact absurd hTz (h' z hz)
theorem F1 {U : Type*} (H : SimpleGraph U) (col : U → ZMod 2)
    (hcol : ∀ a b, H.Adj a b → col a ≠ col b) (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (e : Fin 3 → Sym2 U) (he : ∀ t, e t ∈ X) (hdis : ∀ t t', t ≠ t' → ∀ z ∈ e t, z ∉ e t')
    {p q : U} {t t' : Fin 3} (hp : p ∈ e t) (hq : q ∈ e t') (htt : t ≠ t') (hc : col p = col q)
    (hK : KA H X e p q) : False := by
  obtain ⟨-, -, hpq, M, hn, hch, hM⟩ := hK
  obtain ⟨p', hp', jp⟩ := partner H X hX (he t) hp
  obtain ⟨q', hq', jq⟩ := partner H X hX (he t') hq
  have p'm : p' ∈ e t := hp' ▸ Sym2.mem_mk_right _ _
  have q'm : q' ∈ e t' := hq' ▸ Sym2.mem_mk_right _ _
  have hlen : (p :: (M ++ [q])).length = M.length + 2 := by simp
  have hcl := col_chain H col hcol (p :: (M ++ [q])) (hch.imp fun a b h => h.1) (M.length + 1)
    (by rw [hlen]; omega)
  have e1 : (p :: (M ++ [q]))[M.length + 1]'(by rw [hlen]; omega) = q := by simp
  rw [e1] at hcl
  simp only [List.getElem_cons_zero] at hcl
  have hM0 : M ≠ [] := by
    intro h; subst h
    have := (List.isChain_cons_cons.mp hch).1
    exact hcol _ _ this.1 hc
  have hMl : 1 ≤ M.length := by
    rcases M with _ | ⟨_, _⟩
    · exact absurd rfl hM0
    · simp
  apply hnoR H X hno (p :: (M ++ [q])) hn hch (c₁ := p') (c₂ := q') (a₁ := p) (a₂ := q) rfl
    (glast _ _ _)
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨jp.ne.symm, fun h => hM _ h t p'm, fun h => hdis t t' htt p' p'm (h ▸ hq)⟩
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hdis t t' htt p hp (h ▸ q'm), fun h => hM _ h t' q'm, jq.ne.symm⟩
  · intro h; exact hdis t t' htt p' p'm (h ▸ q'm)
  · exact jp.symm
  · exact jq
  · rw [Sym2.eq_swap, ← hp']; exact he t
  · rw [← hq']; exact he t'
  · rw [hlen]
    have h0 : ((M.length + 1 : ℕ) : ZMod 2) = 0 := by
      rw [hc] at hcl; linear_combination -hcl
    rw [ZMod.natCast_eq_zero_iff_even] at h0
    rw [show M.length + 2 + 1 = (M.length + 1) + 2 by omega]
    exact h0.add even_two
  · rw [hlen]; omega
theorem F2 {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (e : Fin 3 → Sym2 U) (he : ∀ t, e t ∈ X) (hdis : ∀ t t', t ≠ t' → ∀ z ∈ e t, z ∉ e t')
    {v x y : U} {t0 t1 t2 : Fin 3} (hv : v ∈ e t0) (hx : x ∈ e t1) (hy : y ∈ e t2)
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h12 : t1 ≠ t2)
    (K1 : KA H X e v x) (K2 : KA H X e v y) : False := by
  have hsym : ∀ a b, (H.Adj a b ∧ s(a, b) ∉ X) → (H.Adj b a ∧ s(b, a) ∉ X) :=
    fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  obtain ⟨-, -, hvx, M1, n1, c1, hM1⟩ := K1
  obtain ⟨-, -, hvy, M2, n2, c2, hM2⟩ := K2
  set T1 := v :: (M1 ++ [x]) with hT1d
  set T2 := v :: (M2 ++ [y]) with hT2d
  have K1m : ∀ z ∈ T1, ∀ t, z ∈ e t → z = v ∨ z = x := by
    intro z hz t ht
    simp only [T1, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h
    · exact Or.inl h
    · exact absurd ht (hM1 z h t)
    · exact Or.inr h
  have K2m : ∀ z ∈ T2, ∀ t, z ∈ e t → z = v ∨ z = y := by
    intro z hz t ht
    simp only [T2, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with h | h | h
    · exact Or.inl h
    · exact absurd ht (hM2 z h t)
    · exact Or.inr h
  obtain ⟨A', c, B, hT2, hcT1, hB⟩ := last_split (· ∈ T1) T2 ⟨v, List.mem_cons_self, List.mem_cons_self⟩
  obtain ⟨C, D, hT1⟩ := List.append_of_mem hcT1
  have hcT2 : c ∈ T2 := by rw [hT2]; simp
  obtain ⟨nCr, cCr, nD, cD, dCD⟩ := splitL hsym (hT1 ▸ n1) (hT1 ▸ c1)
  obtain ⟨-, -, nB, cB, -⟩ := splitL hsym (hT2 ▸ n2) (hT2 ▸ c2)
  have mC : ∀ z ∈ C, z ∈ T1 := fun z hz => by rw [hT1]; simp [hz]
  have mD : ∀ z ∈ D, z ∈ T1 := fun z hz => by rw [hT1]; simp [hz]
  have mB : ∀ z ∈ B, z ∈ T2 := fun z hz => by rw [hT2]; simp [hz]
  have lT1 : T1.getLast? = some x := glast _ _ _
  have lT2 : T2.getLast? = some y := glast _ _ _
  have hdT1 : T1.head? = some v := rfl
  have lCr : (c :: C.reverse).getLast? = some v := by
    have : c :: C.reverse = (C ++ [c]).reverse := by simp
    rw [this, List.getLast?_reverse, ← hdT1, hT1]
    cases C <;> rfl
  have lD : (c :: D).getLast? = some x := by
    rw [← lT1, hT1, List.getLast?_append]; simp [List.getLast?_cons]
  have lB : (c :: B).getLast? = some y := by
    rw [← lT2, hT2, List.getLast?_append]; simp [List.getLast?_cons]
  obtain ⟨v', hv', jv⟩ := partner H X hX (he t0) hv
  obtain ⟨x', hx', jx⟩ := partner H X hX (he t1) hx
  obtain ⟨y', hy', jy⟩ := partner H X hX (he t2) hy
  have v'm : v' ∈ e t0 := hv' ▸ Sym2.mem_mk_right _ _
  have x'm : x' ∈ e t1 := hx' ▸ Sym2.mem_mk_right _ _
  have y'm : y' ∈ e t2 := hy' ▸ Sym2.mem_mk_right _ _
  have dd : ∀ {a b : U} {s s' : Fin 3}, a ∈ e s → b ∈ e s' → s ≠ s' → a ≠ b :=
    fun ha hb hss h => hdis _ _ hss _ ha (h ▸ hb)
  have v'T1 : v' ∉ T1 := fun h => (K1m _ h t0 v'm).elim (fun h => jv.ne h.symm)
    (fun h => dd v'm hx h01 h)
  have v'T2 : v' ∉ T2 := fun h => (K2m _ h t0 v'm).elim (fun h => jv.ne h.symm)
    (fun h => dd v'm hy h02 h)
  have x'T1 : x' ∉ T1 := fun h => (K1m _ h t1 x'm).elim (fun h => dd x'm hv h01.symm h)
    (fun h => jx.ne h.symm)
  have x'T2 : x' ∉ T2 := fun h => (K2m _ h t1 x'm).elim (fun h => dd x'm hv h01.symm h)
    (fun h => dd x'm hy h12 h)
  have y'T1 : y' ∉ T1 := fun h => (K1m _ h t2 y'm).elim (fun h => dd y'm hv h02.symm h)
    (fun h => dd y'm hx h12.symm h)
  have y'T2 : y' ∉ T2 := fun h => (K2m _ h t2 y'm).elim (fun h => dd y'm hv h02.symm h)
    (fun h => jy.ne h.symm)
  have sCr : ∀ z ∈ c :: C.reverse, z ∈ T1 := by
    intro z hz; rcases List.mem_cons.mp hz with rfl | hz
    · exact hcT1
    · exact mC z (List.mem_reverse.mp hz)
  have sD : ∀ z ∈ c :: D, z ∈ T1 := by
    intro z hz; rcases List.mem_cons.mp hz with rfl | hz
    · exact hcT1
    · exact mD z hz
  have sB : ∀ z ∈ c :: B, z ∈ T2 := by
    intro z hz; rcases List.mem_cons.mp hz with rfl | hz
    · exact hcT2
    · exact mB z hz
  have hDl : 1 ≤ D.length := by
    rcases D with _ | ⟨d, D⟩
    · exfalso
      have : c = x := by simpa using lD
      subst this
      rcases K2m _ hcT2 t1 hx with h | h
      · exact hvx h.symm
      · exact dd hx hy h12 h
    · simp
  have hBl : 1 ≤ B.length := by
    rcases B with _ | ⟨d, B⟩
    · exfalso
      have : c = y := by simpa using lB
      subst this
      rcases K1m _ hcT1 t2 hy with h | h
      · exact hvy h.symm
      · exact dd hy hx h12.symm h
    · simp
  exact tri H X hno C.reverse D B nCr nD nB cCr cD cB lCr lD lB jv jx jy
    (by rw [← hv']; exact he t0) (by rw [← hx']; exact he t1) (by rw [← hy']; exact he t2)
    (fun z hz => dCD z (List.mem_reverse.mp hz))
    (fun z hz hz' => hB z hz' (mC z (List.mem_reverse.mp hz)))
    (fun z hz hz' => hB z hz' (mD z hz))
    (fun h => v'T1 (sCr _ h)) (fun h => v'T1 (sD _ h)) (fun h => v'T2 (sB _ h))
    (fun h => x'T1 (sCr _ h)) (fun h => x'T1 (sD _ h)) (fun h => x'T2 (sB _ h))
    (fun h => y'T1 (sCr _ h)) (fun h => y'T1 (sD _ h)) (fun h => y'T2 (sB _ h))
    (dd v'm x'm h01) (dd v'm y'm h02) (dd x'm y'm h12) hDl hBl
end S58hC
open StrongPerfectGraph.LineGraph SPGT
namespace S58hC
open S58hA
theorem walk {α : Type*} (Rel : α → α → Prop) (idx : α → Fin 3) (G : α → Prop)
    (irr : ∀ x, ¬ Rel x x) (sym : ∀ x y, Rel x y → Rel y x)
    (f2 : ∀ v x y, Rel v x → Rel v y → idx x ≠ idx v → idx y ≠ idx v → idx x ≠ idx y → False)
    (two : ∀ x y z, G x → G y → G z → idx x = idx y → idx y = idx z → x = y ∨ y = z ∨ x = z) :
    ∀ (n : ℕ) (w : List α), w.length ≤ n → w.IsChain Rel → (∀ x ∈ w, G x) →
      (∀ t, ∃ x ∈ w, idx x = t) →
      ∃ v0 v1 v2 v3, Rel v0 v1 ∧ Rel v1 v2 ∧ Rel v2 v3 ∧ idx v1 = idx v2 ∧ idx v0 ≠ idx v1 ∧
        idx v3 ≠ idx v1 ∧ idx v0 ≠ idx v3 := by
  have third : ∀ i k : Fin 3, ∃ t, t ≠ i ∧ t ≠ k := by decide
  intro n
  induction n with
  | zero =>
    intro w hw _ _ hall
    obtain ⟨x, hx, -⟩ := hall 0
    rw [List.length_eq_zero_iff.mp (show w.length = 0 by omega)] at hx; simp at hx
  | succ n ih =>
    intro w hw hc hG hall
    rcases w with _ | ⟨v0, rest⟩
    · obtain ⟨x, hx, -⟩ := hall 0; simp at hx
    by_cases hrep : ∃ x ∈ rest, idx x = idx v0
    · apply ih rest (by simp at hw; omega) hc.tail (fun x hx => hG x (List.mem_cons_of_mem _ hx))
      intro t
      by_cases ht : t = idx v0
      · subst ht; exact hrep
      · obtain ⟨x, hx, hxt⟩ := hall t
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hxt.symm ht
        · exact ⟨x, hx, hxt⟩
    push Not at hrep
    rcases rest with _ | ⟨v1, rest⟩
    · obtain ⟨t, ht, -⟩ := third (idx v0) (idx v0)
      obtain ⟨x, hx, hxt⟩ := hall t
      simp at hx; subst hx; exact absurd hxt.symm ht
    have h01 := hrep v1 List.mem_cons_self
    obtain ⟨r01, hc1⟩ := List.isChain_cons_cons.mp hc
    rcases rest with _ | ⟨v2, rest⟩
    · obtain ⟨t, ht0, ht1⟩ := third (idx v0) (idx v1)
      obtain ⟨x, hx, hxt⟩ := hall t
      simp at hx; rcases hx with rfl | rfl
      · exact absurd hxt.symm ht0
      · exact absurd hxt.symm ht1
    obtain ⟨r12, hc2⟩ := List.isChain_cons_cons.mp hc1
    have h02 := hrep v2 (by simp)
    have h12 : idx v2 = idx v1 := by
      by_contra h
      exact f2 v1 v0 v2 (sym _ _ r01) r12 (Ne.symm h01) h (fun e => h02 e.symm)
    rcases rest with _ | ⟨v3, rest⟩
    · obtain ⟨t, ht0, ht1⟩ := third (idx v0) (idx v1)
      obtain ⟨x, hx, hxt⟩ := hall t
      simp at hx; rcases hx with rfl | rfl | rfl
      · exact absurd hxt.symm ht0
      · exact absurd hxt.symm ht1
      · exact absurd (hxt.symm.trans h12) ht1
    obtain ⟨r23, hc3⟩ := List.isChain_cons_cons.mp hc2
    have h03 := hrep v3 (by simp)
    by_cases h3 : idx v3 = idx v1
    · have g1 := hG v1 (by simp)
      have g2 := hG v2 (by simp)
      have g3 := hG v3 (by simp)
      rcases two v1 v2 v3 g1 g2 g3 h12.symm (h12.trans h3.symm) with h | h | h
      · subst h; exact absurd r12 (irr _)
      · subst h; exact absurd r23 (irr _)
      · subst h
        apply ih (v0 :: v1 :: rest) (by simp at hw ⊢; omega)
          (List.IsChain.cons_cons r01 hc3)
        · intro x hx; apply hG; simp at hx ⊢; tauto
        · intro t
          obtain ⟨x, hx, hxt⟩ := hall t
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | rfl | rfl | hx
          · exact ⟨x, by simp, hxt⟩
          · exact ⟨x, by simp, hxt⟩
          · exact ⟨v1, by simp, h12 ▸ hxt⟩
          · exact ⟨x, by simp, hxt⟩
          · exact ⟨x, by simp [hx], hxt⟩
    · exact ⟨v0, v1, v2, v3, r01, r12, r23, h12.symm, Ne.symm h01, h3, fun h => h03 h.symm⟩
theorem join_chain {U : Type*} {Rel : U → U → Prop} (q : List U) (hc : q.IsChain Rel)
    {c₁ c₂ a₁ a₂ : U} (h1 : q.head? = some a₁) (h2 : q.getLast? = some a₂) (j1 : Rel c₁ a₁)
    (j2 : Rel a₂ c₂) : (c₁ :: (q ++ [c₂])).IsChain Rel := by
  rcases q with _ | ⟨a, q⟩
  · simp at h1
  · simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.cons_append]
    refine List.IsChain.cons_cons j1 ?_
    rw [← List.cons_append]
    refine List.isChain_append.mpr ⟨hc, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    rw [h2] at hx
    simp at hx hy; subst hx; subst hy; exact j2
theorem chain_all {α : Type*} {Rel : α → α → Prop} {Pr : α → Prop} :
    ∀ (l : List α) (x : α), (x :: l).IsChain Rel → Pr x →
      (∀ y z, y ∈ x :: l → z ∈ l → Rel y z → Pr y → Pr z) → ∀ z ∈ x :: l, Pr z := by
  intro l
  induction l with
  | nil => intro x _ hx _ z hz; simp at hz; subst hz; exact hx
  | cons a l ih =>
    intro x hc hx hcl z hz
    obtain ⟨r, hc'⟩ := List.isChain_cons_cons.mp hc
    have ha : Pr a := hcl x a (by simp) (by simp) r hx
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact ih a hc' ha (fun y w hy hw => hcl y w (List.mem_cons_of_mem _ hy)
        (List.mem_cons_of_mem _ hw)) z hz
theorem mkKA {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U)) (e : Fin 3 → Sym2 U)
    {p t' r y : U} (Kp : ∃ t, p ∈ e t) (Kt : ∃ t, t' ∈ e t) (hpt : p ≠ t')
    (hpr : H.Adj p r ∧ s(p, r) ∉ X)
    (hry : Relation.ReflTransGen (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧ (∀ t, u ∉ e t) ∧
      (∀ t, w ∉ e t)) r y)
    (hr : ∀ t, r ∉ e t) (hyt : H.Adj y t' ∧ s(y, t') ∉ X) : KA H X e p t' := by
  obtain ⟨q, hqn, hqc, hq1, hq2⟩ := rtg_track _
    (fun u w h => ⟨⟨h.1.1.symm, by rw [Sym2.eq_swap]; exact h.1.2⟩, h.2.2, h.2.1⟩)
    (fun u h => h.1.1.ne rfl) hry
  have hqK : ∀ z ∈ q, ∀ t, z ∉ e t := by
    apply List.IsChain.induction _ q hqc (fun x y h _ => h.2.2)
    intro lne
    rw [List.head?_eq_some_head lne] at hq1
    rw [Option.some_inj.mp hq1]; exact hr
  obtain ⟨tp, htp⟩ := Kp
  obtain ⟨tt, htt⟩ := Kt
  refine ⟨⟨tp, htp⟩, ⟨tt, htt⟩, hpt, q, ?_, ?_, hqK⟩
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, ⟨hqn, List.nodup_singleton _, ?_⟩⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => hqK p h tp htp, hpt⟩
    · intro a ha b hb e; simp at hb; subst hb; subst e; exact hqK _ ha tt htt
  · exact join_chain q (hqc.imp fun a b h => h.1) hq1 hq2 hpr hyt
theorem restrict_fwd {W : Type*} {R : W → W → Prop} (P : W → Prop) (hR : ∀ u v, R u v → P u → P v)
    {s t : W} (hs : P s) (h : Relation.ReflTransGen R s t) :
    Relation.ReflTransGen (fun u v => R u v ∧ P u ∧ P v) s t ∧ P t := by
  induction h with
  | refl => exact ⟨Relation.ReflTransGen.refl, hs⟩
  | @tail b c _ hbc ih =>
    obtain ⟨h1, h2⟩ := ih
    exact ⟨h1.tail ⟨hbc, h2, hR _ _ hbc h2⟩, hR _ _ hbc h2⟩
theorem rmono {W : Type*} {R S : W → W → Prop} (h : ∀ a b, R a b → S a b) {a b : W}
    (hr : Relation.ReflTransGen R a b) : Relation.ReflTransGen S a b := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcb ih => exact ih.tail (h _ _ hcb)
theorem rsymm {W : Type*} {R : W → W → Prop} (hsym : ∀ a b, R a b → R b a) {a b : W}
    (hr : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcb ih => exact Relation.ReflTransGen.head (hsym _ _ hcb) ih
theorem first_hit {W : Type*} {R : W → W → Prop} (T : W → Prop) {s t : W} (hs : ¬ T s)
    (h : Relation.ReflTransGen R s t) (ht : T t) :
    ∃ m t', Relation.ReflTransGen (fun u v => R u v ∧ ¬ T u ∧ ¬ T v) s m ∧ R m t' ∧ T t' ∧ ¬ T m := by
  have key : ∀ t, Relation.ReflTransGen R s t →
      (Relation.ReflTransGen (fun u v => R u v ∧ ¬ T u ∧ ¬ T v) s t ∧ ¬ T t) ∨
      ∃ m t', Relation.ReflTransGen (fun u v => R u v ∧ ¬ T u ∧ ¬ T v) s m ∧ R m t' ∧ T t' ∧ ¬ T m := by
    intro t h
    induction h with
    | refl => exact Or.inl ⟨Relation.ReflTransGen.refl, hs⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨h1, h2⟩ | h
      · by_cases hc : T c
        · exact Or.inr ⟨b, c, h1, hbc, hc, h2⟩
        · exact Or.inl ⟨h1.tail ⟨hbc, h2, hc⟩, hc⟩
      · exact Or.inr h
  rcases key t h with ⟨-, h2⟩ | h
  · exact absurd ht h2
  · exact h
theorem kreach {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U)) (e : Fin 3 → Sym2 U)
    {p : U} (Kp : ∃ t, p ∈ e t) {y : U}
    (h : Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) p y) :
    ∃ k, (∃ t, k ∈ e t) ∧ Relation.ReflTransGen (KA H X e) p k ∧
      Relation.ReflTransGen (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧ ∀ t, w ∉ e t) k y := by
  induction h with
  | refl => exact ⟨p, Kp, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, Kk, hk, hkb⟩ := ih
    by_cases Kc : ∃ t, c ∈ e t
    · by_cases hkc : k = c
      · subst hkc; exact ⟨k, Kk, hk, Relation.ReflTransGen.refl⟩
      · refine ⟨c, Kc, hk.tail ?_, Relation.ReflTransGen.refl⟩
        rcases Relation.ReflTransGen.cases_head hkb with hkb' | ⟨r, hkr, hrb⟩
        · subst hkb'
          refine ⟨Kk, Kc, hkc, [], ?_, ?_, by simp⟩
          · simp [hkc]
          · simpa using hbc
        · have hr := restrict_fwd (fun z => ∀ t, z ∉ e t) (fun u w h _ => h.2) hkr.2 hrb
          exact mkKA H X e Kk Kc hkc hkr.1 (rmono (fun u w h => ⟨h.1.1, h.2⟩) hr.1) hkr.2 hbc
    · push Not at Kc
      exact ⟨k, Kk, hk, hkb.tail ⟨hbc, Kc⟩⟩
theorem kreach_end {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U)) (e : Fin 3 → Sym2 U)
    {k y : U} (h : Relation.ReflTransGen (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧ ∀ t, w ∉ e t) k y)
    (Ky : ∃ t, y ∈ e t) : k = y := by
  cases h with
  | refl => rfl
  | tail _ h2 => obtain ⟨t, ht⟩ := Ky; exact absurd ht (h2.2 t)
theorem conn2 {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P) {a b : U} (hab : H.Adj a b) (x y : U) (hx : x ≠ a ∧ x ≠ b)
    (hy : y ≠ a ∧ y ≠ b) :
    Relation.ReflTransGen (fun u w => H.Adj u w ∧ u ≠ a ∧ u ≠ b ∧ w ≠ a ∧ w ≠ b) x y := by
  by_contra hxy
  obtain ⟨u, v, huv, i, j, k, hij, hjk, hk, hi', hk', -⟩ :=
    SPGT.S58.subdiv_sep J hJ H φ P hS a b x y hx hy hxy
  rw [List.getElem?_eq_getElem (by omega)] at hi' hk'
  have := adj_consec hS huv hab (i := i) (k := k) (by omega) hk (Option.some_inj.mp hi')
    (Option.some_inj.mp hk')
  omega
end S58hC
open StrongPerfectGraph.LineGraph SPGT
namespace S58hC
open S58hA
theorem final {U : Type*} (H : SimpleGraph U) (X : Set (Sym2 U))
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (K : U → Prop) (inS : U → Prop) {a b q1 r1 m s v : U} (M1 : List U)
    (hba : H.Adj b a) (hbaX : s(b, a) ∈ X) (Ka : K a) (Kb : K b)
    (hqr : H.Adj q1 r1) (hqrX : s(q1, r1) ∈ X) (Kq : K q1) (Kr : K r1)
    (hq1a : q1 ≠ a) (hr1a : r1 ≠ a) (hr1b : r1 ≠ b) (hq1b : q1 ≠ b)
    (hP1n : (q1 :: (M1 ++ [b])).Nodup)
    (hP1c : (q1 :: (M1 ++ [b])).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X))
    (hM1 : ∀ z ∈ M1, ¬ K z)
    (hS1 : ∀ z, inS z → ¬ K z)
    (hcl : ∀ z w, inS z → (H.Adj z w ∧ s(z, w) ∉ X) → w ≠ a → w ≠ b → inS w)
    (hm : H.Adj b m ∧ s(b, m) ∉ X) (hmS : inS m)
    (hconn : ∀ z, inS z → Relation.ReflTransGen
      (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧ inS u ∧ inS w) m z)
    (hs : inS s) (hv : ¬ inS v) (hsv : H.Adj s v) (hva : v ≠ a) (hvb : v ≠ b) (hvq : v ≠ q1)
    (hvr : v ≠ r1) : False := by
  have hsym : ∀ x y, (H.Adj x y ∧ s(x, y) ∉ X) → (H.Adj y x ∧ s(y, x) ∉ X) :=
    fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  have sX : s(s, v) ∈ X := by
    by_contra h
    exact hv (hcl s v hs ⟨hsv, h⟩ hva hvb)
  have nK : ∀ {z w}, K w → inS z → z ≠ w := fun hw hz e => hS1 _ hz (e ▸ hw)
  have hsv' : s ≠ v := fun e => hv (e ▸ hs)
  have neKM : ∀ {z w}, K w → z ∈ M1 → z ≠ w := fun hw hz e => hM1 _ hz (e ▸ hw)
  have hP1' : (q1 :: M1).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X) := by
    have : q1 :: (M1 ++ [b]) = (q1 :: M1) ++ [b] := by simp
    rw [this] at hP1c
    exact (List.isChain_append.mp hP1c).1
  have M1S : ∀ z ∈ q1 :: M1, ¬ inS z := by
    apply chain_all (Pr := fun z => ¬ inS z) M1 q1 hP1' (fun h => hS1 _ h Kq)
    intro y z hy hz hyz hny hz'
    apply hny
    have hya : y ≠ a ∧ y ≠ b := by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hq1a, hq1b⟩
      · exact ⟨neKM Ka hy, neKM Kb hy⟩
    exact hcl z y hz' (hsym _ _ hyz) hya.1 hya.2
  have hab : a ≠ b := hba.ne.symm
  by_cases hvM : v ∈ M1
  · obtain ⟨C, D, hM1eq⟩ := List.append_of_mem hvM
    have eq : q1 :: (M1 ++ [b]) = (q1 :: C) ++ v :: (D ++ [b]) := by rw [hM1eq]; simp
    obtain ⟨nL, cL, nR, cR, dLR⟩ := splitL hsym (eq ▸ hP1n) (eq ▸ hP1c)
    have mC : ∀ z ∈ C, z ∈ M1 := fun z hz => by rw [hM1eq]; simp [hz]
    have mD : ∀ z ∈ D, z ∈ M1 := fun z hz => by rw [hM1eq]; simp [hz]
    have lB : (v :: (q1 :: C).reverse).getLast? = some q1 := by
      have : v :: (q1 :: C).reverse = ((q1 :: C) ++ [v]).reverse := by simp
      rw [this, List.getLast?_reverse]; rfl
    have memB : ∀ z ∈ v :: (q1 :: C).reverse, z = v ∨ z = q1 ∨ z ∈ M1 := by
      intro z hz
      simp only [List.mem_cons, List.reverse_cons, List.mem_append, List.mem_reverse,
        List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (mC z h))
      · exact Or.inr (Or.inl h)
    have memC : ∀ z ∈ v :: (D ++ [b]), z = v ∨ z = b ∨ z ∈ M1 := by
      intro z hz
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (mD z h))
      · exact Or.inr (Or.inl h)
    refine tri H X hno ([] : List U) ((q1 :: C).reverse) (D ++ [b]) (List.nodup_singleton _)
      nL nR (List.isChain_singleton _) cL cR rfl lB (glast _ _ _) hsv.symm hqr hba
      (by rw [Sym2.eq_swap]; exact sX) hqrX hbaX (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ (nK Kr hs) (nK Ka hs) hr1a (by simp) (by simp)
    · intro z hz hz'
      exact dLR z (List.mem_reverse.mp hz) hz'
    · simp only [List.mem_singleton]; exact hsv'
    · intro h
      rcases memB _ h with h | h | h
      · exact hsv' h
      · exact M1S s (by rw [h]; exact List.mem_cons_self) hs
      · exact M1S s (List.mem_cons_of_mem _ h) hs
    · intro h
      rcases memC _ h with h | h | h
      · exact hsv' h
      · exact nK Kb hs h
      · exact M1S s (List.mem_cons_of_mem _ h) hs
    · simp only [List.mem_singleton]; exact fun h => hvr h.symm
    · intro h
      rcases memB _ h with h | h | h
      · exact hvr h.symm
      · exact hqr.ne h.symm
      · exact neKM Kr h rfl
    · intro h
      rcases memC _ h with h | h | h
      · exact hvr h.symm
      · exact hr1b h
      · exact neKM Kr h rfl
    · simp only [List.mem_singleton]; exact fun h => hva h.symm
    · intro h
      rcases memB _ h with h | h | h
      · exact hva h.symm
      · exact hq1a h.symm
      · exact neKM Ka h rfl
    · intro h
      rcases memC _ h with h | h | h
      · exact hva h.symm
      · exact hab h
      · exact neKM Ka h rfl
  · obtain ⟨qS, hqn, hqc, hq1, hq2⟩ := rtg_track _
      (fun x y h => ⟨hsym _ _ h.1, h.2.2, h.2.1⟩) (fun x h => h.1.1.ne rfl) (hconn s hs)
    have qSS : ∀ z ∈ qS, inS z := by
      apply List.IsChain.induction _ qS hqc (fun x y h _ => h.2.2)
      intro lne
      rw [List.head?_eq_some_head lne] at hq1
      rw [Option.some_inj.mp hq1]; exact hmS
    have eq : q1 :: (M1 ++ [b]) = (q1 :: M1) ++ b :: [] := by simp
    obtain ⟨nL, cL, -, -, -⟩ := splitL hsym (eq ▸ hP1n) (eq ▸ hP1c)
    have lB : (b :: (q1 :: M1).reverse).getLast? = some q1 := by
      have : b :: (q1 :: M1).reverse = ((q1 :: M1) ++ [b]).reverse := by simp
      rw [this, List.getLast?_reverse]; rfl
    rcases qS with _ | ⟨m0, qS⟩
    · simp at hq1
    simp only [List.head?_cons, Option.some.injEq] at hq1
    subst hq1
    have nC : (b :: m0 :: qS).Nodup := by
      refine List.nodup_cons.mpr ⟨fun h => nK Kb (qSS b h) rfl, hqn⟩
    have cC : (b :: m0 :: qS).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X) :=
      List.IsChain.cons_cons hm (hqc.imp fun x y h => h.1)
    have lC : (b :: m0 :: qS).getLast? = some s := by
      rw [List.getLast?_cons, hq2]; rfl
    have memB : ∀ z ∈ b :: (q1 :: M1).reverse, z = b ∨ z = q1 ∨ z ∈ M1 := by
      intro z hz
      simp only [List.mem_cons, List.reverse_cons, List.mem_append, List.mem_reverse,
        List.not_mem_nil, or_false] at hz
      rcases hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have memC : ∀ z ∈ b :: m0 :: qS, z = b ∨ inS z := by
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · exact Or.inl h
      · exact Or.inr (qSS z h)
    refine tri H X hno ([] : List U) ((q1 :: M1).reverse) (m0 :: qS) (List.nodup_singleton _)
      nL nC (List.isChain_singleton _) cL cC rfl lB lC hba hqr hsv hbaX hqrX sX
      (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun h => hr1a h.symm)
      (fun h => hva h.symm) (fun h => hvr h.symm) (by simp) (by simp)
    · intro z hz hz'
      exact M1S z (List.mem_reverse.mp hz) (qSS z hz')
    · simp only [List.mem_singleton]; exact hab
    · intro h
      rcases memB _ h with h | h | h
      · exact hab h
      · exact hq1a h.symm
      · exact neKM Ka h rfl
    · intro h
      rcases memC _ h with h | h
      · exact hab h
      · exact hS1 _ h Ka
    · simp only [List.mem_singleton]; exact hr1b
    · intro h
      rcases memB _ h with h | h | h
      · exact hr1b h
      · exact hqr.ne h.symm
      · exact neKM Kr h rfl
    · intro h
      rcases memC _ h with h | h
      · exact hr1b h
      · exact hS1 _ h Kr
    · simp only [List.mem_singleton]; exact hvb
    · intro h
      rcases memB _ h with h | h | h
      · exact hvb h
      · exact hvq h
      · exact hvM h
    · intro h
      rcases memC _ h with h | h
      · exact hvb h
      · exact hv h
end S58hC
open StrongPerfectGraph.LineGraph SPGT
namespace S58hC
open S58hA
theorem sym2_three {U : Type*} {f : Sym2 U} {x y z : U} (hx : x ∈ f) (hy : y ∈ f) (hz : z ∈ f) :
    x = y ∨ y = z ∨ x = z := by
  induction f using Sym2.ind with
  | _ p q =>
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> simp
end S58hC
open S58hC S58hA in
theorem solution {W U : Type*} [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
    (J : SimpleGraph W) (hJ : IsThreeConn J) (H : SimpleGraph U) (φ : W → U) (P : W → W → List U)
    (hS : IsSubdivisionVia J H φ P)
    (col : U → ZMod 2) (hcol : ∀ a b, H.Adj a b → col a ≠ col b)
    (X : Set (Sym2 U)) (hX : X ⊆ H.edgeSet)
    (hno : ∀ p : List U, IsTrack H p → Even (p.length - 1) → 4 ≤ p.length - 1 →
      ∀ f g : Sym2 U, (trackEdgeList p).head? = some f → (trackEdgeList p).getLast? = some g →
        f ∈ X → g ∈ X → ∃ h ∈ (trackEdgeList p).tail.dropLast, h ∈ X)
    (x₀ : U) :
    ¬ ∃ e₁ e₂ e₃ : Sym2 U, e₁ ∈ X ∧ e₂ ∈ X ∧ e₃ ∈ X ∧
      (∀ z, z ∈ e₁ → z ∉ e₂) ∧ (∀ z, z ∈ e₁ → z ∉ e₃) ∧ (∀ z, z ∈ e₂ → z ∉ e₃) ∧
      (∃ z ∈ e₁, Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) x₀ z) ∧
      (∃ z ∈ e₂, Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) x₀ z) ∧
      (∃ z ∈ e₃, Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) x₀ z) := by
  classical
  rintro ⟨e₁, e₂, e₃, h1, h2, h3, d12, d13, d23, ⟨z1, hz1, r1⟩, ⟨z2, hz2, r2⟩, ⟨z3, hz3, r3⟩⟩
  have hsymR : ∀ x y, (H.Adj x y ∧ s(x, y) ∉ X) → (H.Adj y x ∧ s(y, x) ∉ X) :=
    fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  let e : Fin 3 → Sym2 U := ![e₁, e₂, e₃]
  have e0 : e 0 = e₁ := rfl
  have e1 : e 1 = e₂ := rfl
  have e2 : e 2 = e₃ := rfl
  have he : ∀ t, e t ∈ X := by
    intro t; fin_cases t
    · exact h1
    · exact h2
    · exact h3
  have hdis : ∀ t t', t ≠ t' → ∀ z ∈ e t, z ∉ e t' := by
    intro t t' htt z hz hz'
    fin_cases t <;> fin_cases t'
    · exact htt rfl
    · exact d12 z hz hz'
    · exact d13 z hz hz'
    · exact d12 z hz' hz
    · exact htt rfl
    · exact d23 z hz hz'
    · exact d13 z hz' hz
    · exact d23 z hz' hz
    · exact htt rfl
  have dd : ∀ {x y : U} {t t' : Fin 3}, x ∈ e t → y ∈ e t' → t ≠ t' → x ≠ y :=
    fun hx hy htt h => hdis _ _ htt _ hx (h ▸ hy)
  let idx : U → Fin 3 := fun z => if z ∈ e₁ then 0 else if z ∈ e₂ then 1 else 2
  have idx_eq : ∀ z t, z ∈ e t → idx z = t := by
    intro z t hz
    fin_cases t
    · show (if z ∈ e₁ then (0 : Fin 3) else if z ∈ e₂ then 1 else 2) = 0
      rw [if_pos (show z ∈ e₁ from hz)]
    · show (if z ∈ e₁ then (0 : Fin 3) else if z ∈ e₂ then 1 else 2) = 1
      rw [if_neg (fun h => d12 z h hz), if_pos (show z ∈ e₂ from hz)]
    · show (if z ∈ e₁ then (0 : Fin 3) else if z ∈ e₂ then 1 else 2) = 2
      rw [if_neg (fun h => d13 z h hz), if_neg (fun h => d23 z h hz)]
  have memidx : ∀ z, (∃ t, z ∈ e t) → z ∈ e (idx z) := by
    rintro z ⟨t, ht⟩; rw [idx_eq z t ht]; exact ht
  have rr : ∀ {p q : U}, Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) x₀ p →
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) x₀ q →
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) p q :=
    fun hp hq => (rsymm hsymR hp).trans hq
  have kr : ∀ {p q : U}, (∃ t, p ∈ e t) → (∃ t, q ∈ e t) →
      Relation.ReflTransGen (fun a b => H.Adj a b ∧ s(a, b) ∉ X) p q →
      Relation.ReflTransGen (KA H X e) p q := by
    intro p q Kp Kq h
    obtain ⟨k, -, hk, hkq⟩ := kreach H X e Kp h
    rw [← kreach_end H X e hkq Kq]; exact hk
  have K1 : ∃ t, z1 ∈ e t := ⟨0, hz1⟩
  have K2 : ∃ t, z2 ∈ e t := ⟨1, hz2⟩
  have K3 : ∃ t, z3 ∈ e t := ⟨2, hz3⟩
  obtain ⟨l1, c1, g1⟩ := List.exists_isChain_cons_of_relationReflTransGen (kr K1 K2 (rr r1 r2))
  obtain ⟨l2, c2, g2⟩ := List.exists_isChain_cons_of_relationReflTransGen (kr K2 K3 (rr r2 r3))
  have wc : (z1 :: (l1 ++ l2)).IsChain (KA H X e) := by
    rw [← List.cons_append]
    refine List.isChain_append.mpr ⟨c1, c2.tail, ?_⟩
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), g1] at hx
    simp only [Option.mem_def, Option.some.injEq] at hx
    subst hx
    rcases l2 with _ | ⟨y', l2⟩
    · simp at hy
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact (List.isChain_cons_cons.mp c2).1
  have wG : ∀ x ∈ z1 :: (l1 ++ l2), ∃ t, x ∈ e t :=
    List.IsChain.induction _ _ wc (fun x y h _ => h.2.1) (fun _ => K1)
  have z2w : z2 ∈ z1 :: (l1 ++ l2) := by
    have := List.getLast_mem (List.cons_ne_nil z1 l1)
    rw [g1] at this
    rcases List.mem_cons.mp this with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  have z3w : z3 ∈ z1 :: (l1 ++ l2) := by
    have := List.getLast_mem (List.cons_ne_nil z2 l2)
    rw [g2] at this
    rcases List.mem_cons.mp this with h | h
    · exact absurd h (dd (show z3 ∈ e 2 from hz3) (show z2 ∈ e 1 from hz2) (by decide))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ h)
  have wall : ∀ t, ∃ x ∈ z1 :: (l1 ++ l2), idx x = t := by
    intro t; fin_cases t
    · exact ⟨z1, List.mem_cons_self, idx_eq _ _ hz1⟩
    · exact ⟨z2, z2w, idx_eq _ _ hz2⟩
    · exact ⟨z3, z3w, idx_eq _ _ hz3⟩
  obtain ⟨v0, b, a, v3, K01, Kba, Kav3, hk, h0k, h3k, h03⟩ :=
    walk (KA H X e) idx (fun z => ∃ t, z ∈ e t) (fun x h => h.2.2.1 rfl) (fun x y h => KA_symm h)
      (fun v x y hx hy n1 n2 n3 => F2 H X hX hno e he hdis (memidx v hx.1) (memidx x hx.2.1)
        (memidx y hy.2.1) (Ne.symm n1) (Ne.symm n2) n3 hx hy)
      (fun x y z gx gy gz exy eyz => sym2_three (memidx x gx) (exy ▸ memidx y gy)
        (exy ▸ eyz ▸ memidx z gz))
      _ _ le_rfl wc wG wall
  set k := idx b with hkdef
  have hb : b ∈ e k := memidx b Kba.1
  have ha : a ∈ e k := by rw [hk]; exact memidx a Kba.2.1
  have hv0 : v0 ∈ e (idx v0) := memidx v0 K01.1
  have hv3 : v3 ∈ e (idx v3) := memidx v3 Kav3.2.1
  have hba_ne : b ≠ a := Kba.2.2.1
  obtain ⟨a', hea', -⟩ := partner H X hX (he k) hb
  have hek : e k = s(b, a) := by
    have : a ∈ s(b, a') := hea' ▸ ha
    rcases Sym2.mem_iff.mp this with h | h
    · exact absurd h.symm hba_ne
    · rw [hea', h]
  have hbaX : s(b, a) ∈ X := hek ▸ he k
  have hba : H.Adj b a := hX hbaX
  have Ka : ∃ t, a ∈ e t := ⟨k, ha⟩
  have Kb : ∃ t, b ∈ e t := ⟨k, hb⟩
  have neK : ∀ {z}, (∀ t, z ∉ e t) → z ≠ a ∧ z ≠ b :=
    fun hz => ⟨fun h => hz k (h ▸ ha), fun h => hz k (h ▸ hb)⟩
  obtain ⟨-, -, -, M3, n3, c3, hM3⟩ := Kba
  rcases M3 with _ | ⟨m, M3'⟩
  · exfalso
    have : H.Adj b a ∧ s(b, a) ∉ X := by simpa using c3
    exact this.2 hbaX
  rw [List.cons_append] at c3
  have hm : H.Adj b m ∧ s(b, m) ∉ X := (List.isChain_cons_cons.mp c3).1
  have c3' : ((m :: M3') ++ [a]).IsChain (fun a b => H.Adj a b ∧ s(a, b) ∉ X) := by
    rw [List.cons_append]; exact (List.isChain_cons_cons.mp c3).2
  obtain ⟨cM, -, jM⟩ := List.isChain_append.mp c3'
  set m' := (m :: M3').getLast (List.cons_ne_nil _ _) with hm'def
  have hm'a : H.Adj m' a ∧ s(m', a) ∉ X :=
    jM m' (by rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]; rfl) a rfl
  have hRNsym : ∀ x y, ((H.Adj x y ∧ s(x, y) ∉ X) ∧ (∀ t, x ∉ e t) ∧ (∀ t, y ∉ e t)) →
      ((H.Adj y x ∧ s(y, x) ∉ X) ∧ (∀ t, y ∉ e t) ∧ (∀ t, x ∉ e t)) :=
    fun x y h => ⟨hsymR _ _ h.1, h.2.2, h.2.1⟩
  have hmm' : Relation.ReflTransGen (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧ (∀ t, u ∉ e t) ∧
      (∀ t, w ∉ e t)) m m' := by
    apply chain_all (Pr := fun z => Relation.ReflTransGen (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧
      (∀ t, u ∉ e t) ∧ (∀ t, w ∉ e t)) m z) M3' m cM Relation.ReflTransGen.refl
    · intro y z hy hz hyz h
      exact h.tail ⟨hyz, hM3 y hy, hM3 z (List.mem_cons_of_mem _ hz)⟩
    · exact List.getLast_mem _
  have Km : ∀ t, m ∉ e t := hM3 m List.mem_cons_self
  have Km' : ∀ t, m' ∉ e t := hM3 m' (List.getLast_mem _)
  let inS : U → Prop := fun z => Relation.ReflTransGen
    (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧ u ≠ a ∧ u ≠ b ∧ w ≠ a ∧ w ≠ b) m z
  have hS1 : ∀ z, inS z → ¬ ∃ t, z ∈ e t := by
    intro z hz hKz
    obtain ⟨y, t', hmy, hyt, Kt', -⟩ := first_hit (fun z => ∃ t, z ∈ e t)
      (fun ⟨t, h⟩ => Km t h) hz hKz
    have hmy' : Relation.ReflTransGen (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧ (∀ t, u ∉ e t) ∧
        (∀ t, w ∉ e t)) m y :=
      rmono (fun u w h => ⟨h.1.1, fun t hu => h.2.1 ⟨t, hu⟩, fun t hw => h.2.2 ⟨t, hw⟩⟩) hmy
    have KAb := mkKA H X e Kb Kt' (fun h => hyt.2.2.2.2 h.symm) hm hmy' Km hyt.1
    have KAa := mkKA H X e Ka Kt' (fun h => hyt.2.2.2.1 h.symm) (hsymR _ _ hm'a)
      ((rsymm hRNsym hmm').trans hmy') Km' hyt.1
    obtain ⟨tt, htt⟩ := Kt'
    have httk : k ≠ tt := by
      rintro rfl; rw [hek] at htt
      rcases Sym2.mem_iff.mp htt with h | h
      · exact hyt.2.2.2.2 h
      · exact hyt.2.2.2.1 h
    by_cases hcb : col b = col t'
    · exact F1 H col hcol X hX hno e he hdis hb htt httk hcb KAb
    · have hca : col a = col t' := by
        by_contra h; exact zmod2_three (hcol b a hba) h hcb
      exact F1 H col hcol X hX hno e he hdis ha htt httk hca KAa
  have hS1' : ∀ z, inS z → ∀ t, z ∉ e t := fun z hz t h => hS1 z hz ⟨t, h⟩
  have hcl : ∀ z w, inS z → (H.Adj z w ∧ s(z, w) ∉ X) → w ≠ a → w ≠ b → inS w :=
    fun z w hz hzw hwa hwb => hz.tail ⟨hzw, (neK (hS1' z hz)).1, (neK (hS1' z hz)).2, hwa, hwb⟩
  have hconnb : ∀ z, inS z → Relation.ReflTransGen
      (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧ inS u ∧ inS w) m z := by
    intro z hz
    exact rmono (fun u w h => ⟨h.1.1, h.2.1, h.2.2⟩)
      (restrict_fwd inS (fun u w h hu => hu.tail h) Relation.ReflTransGen.refl hz).1
  have hm'S : inS m' := rmono (fun u w h => ⟨h.1, (neK h.2.1).1, (neK h.2.1).2,
    (neK h.2.2).1, (neK h.2.2).2⟩) hmm'
  have hconna : ∀ z, inS z → Relation.ReflTransGen
      (fun u w => (H.Adj u w ∧ s(u, w) ∉ X) ∧ inS u ∧ inS w) m' z :=
    fun z hz => (rsymm (fun x y h => ⟨hsymR _ _ h.1, h.2.2, h.2.1⟩) (hconnb m' hm'S)).trans
      (hconnb z hz)
  have hv0a : v0 ≠ a := dd hv0 ha (hk ▸ h0k)
  have hv0b : v0 ≠ b := dd hv0 hb h0k
  have hv3a : v3 ≠ a := dd hv3 ha (hk ▸ h3k)
  have hv3b : v3 ≠ b := dd hv3 hb h3k
  have hc2 := conn2 J hJ H φ P hS hba.symm m v0 (neK Km) ⟨hv0a, hv0b⟩
  obtain ⟨s, v, -, hsv, hvS, hsS⟩ := first_hit (fun z => ¬ inS z)
    (not_not.mpr Relation.ReflTransGen.refl) hc2 (fun h => hS1 v0 h ⟨_, hv0⟩)
  have hsS' : inS s := not_not.mp hsS
  obtain ⟨r0, her0, jr0⟩ := partner H X hX (he _) hv0
  obtain ⟨r3, her3, jr3⟩ := partner H X hX (he _) hv3
  have hr0 : r0 ∈ e (idx v0) := her0 ▸ Sym2.mem_mk_right _ _
  have hr3 : r3 ∈ e (idx v3) := her3 ▸ Sym2.mem_mk_right _ _
  obtain ⟨-, -, -, M1, n1, cc1, hM1⟩ := K01
  obtain ⟨-, -, -, M2, n2, cc2, hM2⟩ := KA_symm Kav3
  by_cases hv : v ≠ v0 ∧ v ≠ r0
  · exact final H X hno (fun z => ∃ t, z ∈ e t) inS M1 hba hbaX Ka Kb jr0
      (her0 ▸ he _) ⟨_, hv0⟩ ⟨_, hr0⟩ hv0a (dd hr0 ha (hk ▸ h0k)) (dd hr0 hb h0k) hv0b n1 cc1
      (fun z hz ⟨t, ht⟩ => hM1 z hz t ht) hS1 hcl hm Relation.ReflTransGen.refl hconnb hsS' hvS
      hsv.1 hsv.2.2.2.1 hsv.2.2.2.2 hv.1 hv.2
  · have hvi : v ∈ e (idx v0) := by
      by_cases h : v = v0
      · exact h ▸ hv0
      · have : v = r0 := by by_contra h'; exact hv ⟨h, h'⟩
        exact this ▸ hr0
    exact final H X hno (fun z => ∃ t, z ∈ e t) inS M2 hba.symm (by rw [Sym2.eq_swap]; exact hbaX)
      Kb Ka jr3 (her3 ▸ he _) ⟨_, hv3⟩ ⟨_, hr3⟩ hv3b (dd hr3 hb h3k) (dd hr3 ha (hk ▸ h3k)) hv3a
      n2 cc2 (fun z hz ⟨t, ht⟩ => hM2 z hz t ht) hS1 (fun z w hz hr h1 h2 => hcl z w hz hr h2 h1)
      (hsymR _ _ hm'a) hm'S hconna hsS' hvS hsv.1 hsv.2.2.2.2 hsv.2.2.2.1
      (dd hvi hv3 h03) (dd hvi hr3 h03)
