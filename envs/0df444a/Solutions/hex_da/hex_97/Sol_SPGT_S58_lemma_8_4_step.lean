-- Prove2me | solution 1 for SPGT.S58.lemma_8_4_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:05:34.294637+00:00
-- url     : https://prove2.me/submissions/1fe29b66-3058-41a4-b4d3-1c3324830372

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Theorems.hex_69.hex_cf.Thm_SPGT_S58_lemma_5_7
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_f3.hex_22.Thm_SPGT_S58_outcome1_enlargement
import Theorems.hex_33.hex_b8.Thm_SPGT_S58_crst_8_3
import Theorems.hex_97.hex_83.Thm_SPGT_S58_choice_is_appearance

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT

namespace S58gSt

theorem hole_of_path {V : Type*} (G : SimpleGraph V) (y : V) (Q : List V)
    (hQ : IsInducedPath G Q) (h3 : 3 ≤ Q.length) (hy : y ∉ Q)
    (hadj : ∀ k (hk : k < Q.length), (G.Adj y Q[k] ↔ k = 0 ∨ k = Q.length - 1)) :
    IsHole G (y :: Q) := by
  refine ⟨by simp; omega, List.nodup_cons.mpr ⟨hy, hQ.2.1⟩, ?_⟩
  intro i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [List.length_cons] at hi hj
  simp only [List.get_eq_getElem, List.length_cons]
  rcases i with _ | i <;> rcases j with _ | j
  · simp only [List.getElem_cons_zero, SimpleGraph.irrefl, false_iff]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hadj j (by omega), Nat.mod_eq_of_lt (by omega)]
    constructor
    · rintro (h | h)
      · left; omega
      · right; rw [show j + 1 + 1 = Q.length + 1 by omega, Nat.mod_self]
    · rintro (h | h)
      · left; omega
      · right
        by_contra hne
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, hadj i (by omega), Nat.mod_eq_of_lt (show 0 + 1 < Q.length + 1 by omega)]
    constructor
    · rintro (h | h)
      · right; omega
      · left; rw [show i + 1 + 1 = Q.length + 1 by omega, Nat.mod_self]
    · rintro (h | h)
      · by_contra hne
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · left; omega
  · simp only [List.getElem_cons_succ]
    have := hQ.2.2 ⟨i, by omega⟩ ⟨j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    constructor
    · rintro (h | h)
      · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (h | h)
      · left
        rcases Nat.lt_or_ge (i + 1 + 1) (Q.length + 1) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h; omega
        · rw [show i + 1 + 1 = Q.length + 1 by omega, Nat.mod_self] at h; omega
      · right
        rcases Nat.lt_or_ge (j + 1 + 1) (Q.length + 1) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h; omega
        · rw [show j + 1 + 1 = Q.length + 1 by omega, Nat.mod_self] at h; omega

theorem deg3 {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J) (w : W) :
    ∃ v₁ v₂ v₃, J.Adj w v₁ ∧ J.Adj w v₂ ∧ J.Adj w v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ := by
  classical
  by_contra hcon
  push Not at hcon
  -- the neighbourhood has at most two elements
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

theorem nodup_head_last {V : Type*} (l : List V) (hl : l.Nodup) (h : V)
    (h1 : l.head? = some h) (h2 : l.getLast? = some h) : l.length = 1 := by
  rcases l with _ | ⟨a, t⟩
  · simp at h1
  · rcases t with _ | ⟨b, t⟩
    · rfl
    · exfalso
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [List.getLast?_eq_getLast_of_ne_nil (by simp)] at h2
      simp only [Option.some.injEq] at h2
      have hm : (a :: b :: t).getLast (by simp) ∈ b :: t := by
        rw [List.getLast_cons (by simp)]; exact List.getLast_mem _
      rw [h2] at hm
      exact (List.nodup_cons.mp hl).1 hm

theorem same_edge {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (hR : IsAppearance J G R) (u v w x : W) (huv : J.Adj u v) (hwx : J.Adj w x) (z : V)
    (h1 : z ∈ R u v) (h2 : z ∈ R w x) : s(u, v) = s(w, x) := by
  by_contra h
  exact hR.2.1 u v w x huv hwx h z h1 h2

theorem k4_of_card {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (hJ : IsThreeConn J)
    (hc : Fintype.card W ≤ 4) : IsK4Graph J := by
  have h4 : Fintype.card W = 4 := le_antisymm hc hJ.1
  have hadj : ∀ x y, J.Adj x y ↔ x ≠ y := by
    intro x y
    refine ⟨fun h => h.ne, fun hxy => ?_⟩
    obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 J hJ x
    let T : Finset W := {x, v₁, v₂, v₃}
    have hT : T.card = 4 := by
      have n1 : x ≠ v₁ := h1.ne
      have n2 : x ≠ v₂ := h2.ne
      have n3 : x ≠ v₃ := h3.ne
      simp [T, n1, n2, n3, h12, h13, h23]
    have hu : T = Finset.univ := Finset.eq_univ_of_card T (by rw [hT, h4])
    have hy : y ∈ T := by rw [hu]; exact Finset.mem_univ y
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact h1
    · exact h2
    · exact h3
  let e : W ≃ Fin 4 := Fintype.equivFinOfCardEq h4
  refine ⟨⟨e, ?_⟩⟩
  intro a b
  rw [SimpleGraph.top_adj, hadj, ne_eq, e.injective.eq_iff]

end S58gSt

open S58gSt SPGT.S58

theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnd : IsK4Graph J → IsNondegenerateSS J G S N) (y : V) (hy : y ∉ ssVerts J S)
    (R₁ R₂ : W → W → List V) (hR₁ : IsChoiceOfRungs J G S N R₁) (hR₂ : IsChoiceOfRungs J G S N R₂)
    (hsat₁ : Saturates J (appS R₁) (appN J R₁) {x | G.Adj y x})
    (hsat₂ : ¬ Saturates J (appS R₂) (appN J R₂) {x | G.Adj y x})
    (hdiff : ∃ a b, J.Adj a b ∧ ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R₁ u v = R₂ u v) :
    IsK4Graph J ∨ EnlargementAppearsNondeg J G ∨ (IsK4Graph J ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') := by
  classical
  let X : Set V := {x | G.Adj y x}
  have hA₂ : IsAppearance J G R₂ := choice_is_appearance G hG J hJ S N hS R₂ hR₂
  have hsubA : ∀ z, z ∈ appVerts J R₂ → z ∈ ssVerts J S := by
    rintro z ⟨u, v, huv, hz⟩; exact ⟨u, v, huv, (hR₂ u v huv).1.2.1 z hz⟩
  have hyA : y ∉ appVerts J R₂ := fun h => hy (hsubA y h)
  let X' : Set V := X ∩ appVerts J R₂
  have hno : ∀ Q : List V, IsInducedPath G Q → (∀ z ∈ Q, z ∈ appVerts J R₂) → Even Q.length →
      4 ≤ Q.length → ∀ a b, Q.head? = some a → Q.getLast? = some b → a ∈ X' → b ∈ X' →
      ∃ z ∈ Q.tail.dropLast, z ∈ X' := by
    intro Q hQ hQA hev h4 a b ha hb haX hbX
    by_contra hcon
    push Not at hcon
    have hyQ : y ∉ Q := fun h => hyA (hQA y h)
    have h0 : Q[0]'(by omega) = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
      exact Option.some.inj ha
    have hL : Q[Q.length - 1]'(by omega) = b := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
      exact Option.some.inj hb
    have hhole := hole_of_path G y Q hQ (by omega) hyQ (by
      intro k hk
      constructor
      · intro hadj
        by_contra hk'
        push Not at hk'
        have hmem : Q[k] ∈ Q.tail.dropLast := by
          rw [List.mem_iff_getElem]
          refine ⟨k - 1, by simp; omega, ?_⟩
          simp only [List.getElem_dropLast, List.getElem_tail]
          congr 1; omega
        exact hcon _ hmem ⟨hadj, hQA _ (List.getElem_mem hk)⟩
      · rintro (rfl | h)
        · rw [h0]; exact haX.1
        · subst h; rw [hL]; exact hbX.1)
    have he := hG.1 _ hhole
    rw [List.length_cons, Nat.even_add_one] at he
    exact he hev
  obtain ⟨a, b, hab, hd⟩ := hdiff
  -- forks
  let Fork : W → Prop := fun w => ∃ v₁ v₂ h₁ h₂, v₁ ≠ v₂ ∧ J.Adj w v₁ ∧ J.Adj w v₂ ∧
    (R₂ w v₁).head? = some h₁ ∧ (R₂ w v₂).head? = some h₂ ∧ h₁ ∈ X' ∧ h₂ ∈ X'
  have hh : ∀ w v, J.Adj w v → ∃ h, (R₂ w v).head? = some h := fun w v hv => by
    have hne := (hA₂.1 w v hv).1.1
    cases hl : R₂ w v with
    | nil => exact absurd hl hne
    | cons c t => exact ⟨c, rfl⟩
  have hfork : ∀ w, w ≠ a → w ≠ b → Fork w := by
    intro w hwa hwb
    have heq : ∀ v, J.Adj w v → R₁ w v = R₂ w v := fun v hv => hd w v hv (by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
      · exact hwa h
      · exact hwb h)
    have hbad : ∀ v v' h h', J.Adj w v → J.Adj w v' → (R₂ w v).head? = some h →
        (R₂ w v').head? = some h' → h ∉ X → h' ∉ X → v = v' := by
      intro v v' h h' hv hv' hh1 hh2 hn1 hn2
      refine hsat₁ w v v' hv hv' (fun hs => hn1 (hs ⟨⟨v, hv, by rw [heq v hv]; exact hh1⟩, ?_⟩))
        (fun hs => hn2 (hs ⟨⟨v', hv', by rw [heq v' hv']; exact hh2⟩, ?_⟩))
      · show h ∈ R₁ w v
        rw [heq v hv]; exact List.mem_of_head? hh1
      · show h' ∈ R₁ w v'
        rw [heq v' hv']; exact List.mem_of_head? hh2
    obtain ⟨v₁, v₂, v₃, h1, h2, h3, h12, h13, h23⟩ := deg3 J hJ w
    obtain ⟨k₁, hk1⟩ := hh w v₁ h1
    obtain ⟨k₂, hk2⟩ := hh w v₂ h2
    obtain ⟨k₃, hk3⟩ := hh w v₃ h3
    have m1 : k₁ ∈ appVerts J R₂ := ⟨w, v₁, h1, List.mem_of_head? hk1⟩
    have m2 : k₂ ∈ appVerts J R₂ := ⟨w, v₂, h2, List.mem_of_head? hk2⟩
    have m3 : k₃ ∈ appVerts J R₂ := ⟨w, v₃, h3, List.mem_of_head? hk3⟩
    by_cases g1 : k₁ ∈ X <;> by_cases g2 : k₂ ∈ X <;> by_cases g3 : k₃ ∈ X
    · exact ⟨v₁, v₂, k₁, k₂, h12, h1, h2, hk1, hk2, ⟨g1, m1⟩, ⟨g2, m2⟩⟩
    · exact ⟨v₁, v₂, k₁, k₂, h12, h1, h2, hk1, hk2, ⟨g1, m1⟩, ⟨g2, m2⟩⟩
    · exact ⟨v₁, v₃, k₁, k₃, h13, h1, h3, hk1, hk3, ⟨g1, m1⟩, ⟨g3, m3⟩⟩
    · exact absurd (hbad v₂ v₃ k₂ k₃ h2 h3 hk2 hk3 g2 g3) h23
    · exact ⟨v₂, v₃, k₂, k₃, h23, h2, h3, hk2, hk3, ⟨g2, m2⟩, ⟨g3, m3⟩⟩
    · exact absurd (hbad v₁ v₃ k₁ k₃ h1 h3 hk1 hk3 g1 g3) h13
    · exact absurd (hbad v₁ v₂ k₁ k₂ h1 h2 hk1 hk2 g1 g2) h12
    · exact absurd (hbad v₁ v₂ k₁ k₂ h1 h2 hk1 hk2 g1 g2) h12
  have hfin : ∀ p q, (∀ w, Fork w → w = p ∨ w = q) → IsK4Graph J := by
    intro p q hpq
    apply k4_of_card J hJ
    have hsub : (Finset.univ : Finset W) ⊆ {a, b, p, q} := by
      intro w _
      by_cases hwa : w = a
      · simp [hwa]
      by_cases hwb : w = b
      · simp [hwb]
      rcases hpq w (hfork w hwa hwb) with h | h <;> simp [h]
    have := Finset.card_le_card hsub
    have h4 : ({a, b, p, q} : Finset W).card ≤ 4 := Finset.card_le_four
    simp only [Finset.card_univ] at this
    omega
  have hcol := hA₂.2.2.2.2
  rcases SPGT.S58.lemma_5_7 G J hJ R₂ hA₂ X' (fun z hz => hz.2) hno with
    h1 | ⟨b₀, hb⟩ | ⟨b1, b2, hb12, hb⟩ | ⟨b1, b2, hb12, hb⟩ | ⟨b1, b2, hb12, hodd, hb⟩ |
    ⟨c1, c2, hc1, hc2, hnb, -, hXc⟩
  · exfalso
    apply hsat₂
    intro u v w huv huw hv hw
    exact h1 u v w huv huw (fun h => hv (h.trans Set.inter_subset_left))
      (fun h => hw (h.trans Set.inter_subset_left))
  · left
    refine hfin b₀ b₀ ?_
    rintro w ⟨v₁, v₂, k₁, k₂, hne, hv1, hv2, hk1, hk2, hx1, hx2⟩
    left
    by_contra hwb
    obtain ⟨t₁, ht1, hht1⟩ := hb hx1
    obtain ⟨t₂, ht2, hht2⟩ := hb hx2
    have e1 := same_edge J G R₂ hA₂ w v₁ b₀ t₁ hv1 ht1 k₁ (List.mem_of_head? hk1) (List.mem_of_head? hht1)
    have e2 := same_edge J G R₂ hA₂ w v₂ b₀ t₂ hv2 ht2 k₂ (List.mem_of_head? hk2) (List.mem_of_head? hht2)
    have f1 : v₁ = b₀ := by
      rcases Sym2.eq_iff.mp e1 with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hwb
      · exact h
    have f2 : v₂ = b₀ := by
      rcases Sym2.eq_iff.mp e2 with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hwb
      · exact h
    exact hne (f1.trans f2.symm)
  · left
    refine hfin b1 b1 ?_
    rintro w ⟨v₁, v₂, k₁, k₂, hne, hv1, hv2, hk1, hk2, hx1, hx2⟩
    exfalso
    have e1 := same_edge J G R₂ hA₂ w v₁ b1 b2 hv1 hb12 k₁ (List.mem_of_head? hk1) (hb hx1)
    have e2 := same_edge J G R₂ hA₂ w v₂ b1 b2 hv2 hb12 k₂ (List.mem_of_head? hk2) (hb hx2)
    rw [← e2] at e1
    rcases Sym2.eq_iff.mp e1 with ⟨-, h⟩ | ⟨h, h'⟩
    · exact hne h
    · exact hne (h'.trans h)
  · left
    refine hfin b1 b2 ?_
    rintro w ⟨v₁, v₂, k₁, k₂, hne, hv1, hv2, hk1, hk2, hx1, hx2⟩
    have hcase : ∀ v k, J.Adj w v → (R₂ w v).head? = some k → k ∈ X' →
        (w = b1 ∨ w = b2) ∨ v = b1 := by
      intro v k hv hk hx
      by_cases hS' : k ∈ appS R₂ b1 b2
      · have e := same_edge J G R₂ hA₂ w v b1 b2 hv hb12 k (List.mem_of_head? hk) hS'
        left
        rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
      · have hk' : k ∈ X' \ appS R₂ b1 b2 := ⟨hx, hS'⟩
        rw [hb] at hk'
        obtain ⟨t, ht, hht⟩ := hk'.1
        have e := same_edge J G R₂ hA₂ w v b1 t hv ht k (List.mem_of_head? hk) (List.mem_of_head? hht)
        rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨-, h⟩
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    rcases hcase v₁ k₁ hv1 hk1 hx1 with h | h
    · exact h
    rcases hcase v₂ k₂ hv2 hk2 hx2 with h' | h'
    · exact h'
    exact absurd (h.trans h'.symm) hne
  · left
    refine hfin b1 b2 ?_
    rintro w ⟨v₁, v₂, k₁, k₂, hne, hv1, hv2, hk1, hk2, hx1, hx2⟩
    by_contra hw
    push Not at hw
    have hcase : ∀ v k, J.Adj w v → (R₂ w v).head? = some k → k ∈ X' →
        (v = b1 ∧ (R₂ b1 w).head? = some k) ∨ (v = b2 ∧ (R₂ b2 w).head? = some k) := by
      intro v k hv hk hx
      by_cases hS' : k ∈ appS R₂ b1 b2
      · have e := same_edge J G R₂ hA₂ w v b1 b2 hv hb12 k (List.mem_of_head? hk) hS'
        exfalso
        rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
        · exact hw.1 h
        · exact hw.2 h
      · have hk' : k ∈ X' \ appS R₂ b1 b2 := ⟨hx, hS'⟩
        rw [hb] at hk'
        rcases hk'.1 with ⟨t, ht, hht⟩ | ⟨t, ht, hht⟩
        · have e := same_edge J G R₂ hA₂ w v b1 t hv ht k (List.mem_of_head? hk) (List.mem_of_head? hht)
          rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h1', h2'⟩
          · exact absurd h hw.1
          · left; subst h1'; exact ⟨h2', hht⟩
        · have e := same_edge J G R₂ hA₂ w v b2 t hv ht k (List.mem_of_head? hk) (List.mem_of_head? hht)
          rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h1', h2'⟩
          · exact absurd h hw.2
          · right; subst h1'; exact ⟨h2', hht⟩
    -- both b1 and b2 occur
    have hlen1 : ∀ c k, J.Adj w c → (R₂ w c).head? = some k → (R₂ c w).head? = some k →
        (R₂ w c).length = 1 := by
      intro c k hc hk1' hk2'
      rw [(hA₂.1 w c hc).2, List.head?_reverse] at hk2'
      exact nodup_head_last _ (hA₂.1 w c hc).1.2.1 k hk1' hk2'
    obtain ⟨col, hc⟩ := hcol
    have key : ∀ x y z : ZMod 2, x + y = 1 → x + z = 1 → y + z = 1 → False := by decide
    have hodd' : ((R₂ b1 b2).length : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
    rcases hcase v₁ k₁ hv1 hk1 hx1 with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;>
      rcases hcase v₂ k₂ hv2 hk2 hx2 with ⟨e2, f2⟩ | ⟨e2, f2⟩
    · exact hne (e1.trans e2.symm)
    · subst e1; subst e2
      have l1 := hlen1 _ _ hv1 hk1 f1
      have l2 := hlen1 _ _ hv2 hk2 f2
      have c1 := hc w v₁ hv1
      have c2 := hc w v₂ hv2
      rw [l1] at c1; rw [l2] at c2
      exact key _ _ _ (by simpa using c1) (by simpa using c2) (by rw [hc v₁ v₂ hb12, hodd'])
    · subst e1; subst e2
      have l1 := hlen1 _ _ hv1 hk1 f1
      have l2 := hlen1 _ _ hv2 hk2 f2
      have c1 := hc w v₁ hv1
      have c2 := hc w v₂ hv2
      rw [l1] at c1; rw [l2] at c2
      exact key _ _ _ (by simpa using c2) (by simpa using c1) (by rw [hc v₂ v₁ hb12, hodd'])
    · exact hne (e1.trans e2.symm)
  · have hIP : IsInducedPath G [y] := ⟨by simp, by simp, fun i j => by
      fin_cases i; fin_cases j; simp⟩
    have enl : (IsK4Graph J → ¬ IsDegenerateApp J R₂) → EnlargementAppearsNondeg J G := fun hnd' =>
      outcome1_enlargement G hG J hJ R₂ hA₂ hnd' [y] hIP (by simpa using hyA) y y rfl rfl c1 c2
        hc1 hc2 hnb
        (fun x hx => (show x ∈ X' by rw [hXc]; exact Or.inl hx).1)
        (fun x hx => (show x ∈ X' by rw [hXc]; exact Or.inr hx).1)
        (by
          intro z hz x hx hadj
          simp only [List.mem_singleton] at hz
          subst hz
          have : x ∈ X' := ⟨hadj, hx⟩
          rw [hXc] at this
          rcases this with h | h
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inr ⟨rfl, h⟩)
    by_cases hK : IsK4Graph J
    · by_cases hov : ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R'
      · exact Or.inr (Or.inr ⟨hK, hov⟩)
      · exact Or.inr (Or.inl (enl (fun _ => (crst_8_3 G hG J hJ S N hS (hnd hK) hov R₂ hR₂).2)))
    · exact Or.inr (Or.inl (enl (fun h => absurd h hK)))
