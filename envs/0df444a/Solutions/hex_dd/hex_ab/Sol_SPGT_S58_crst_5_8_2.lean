-- Prove2me | solution 2 for SPGT.S58.crst_5_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:04:58.212507+00:00
-- url     : https://prove2.me/submissions/b659f0b3-a32d-4a0b-a161-3e210425e4de

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_b8.hex_61.Thm_SPGT_S58_crst_5_8_single
import Theorems.hex_06.hex_2b.Thm_SPGT_S58_crst_5_8_claim1
import Theorems.hex_4f.hex_10.Thm_SPGT_S58_crst_5_8_claim2
import Theorems.hex_46.hex_b6.Thm_SPGT_S58_crst_5_8_claim3
import Theorems.hex_08.hex_63.Thm_SPGT_S58_crst_5_8_claim4b
import Theorems.hex_b0.hex_1c.Thm_SPGT_S58_crst_5_8_claim6
import Theorems.hex_8f.hex_0f.Thm_SPGT_S58_crst_5_8_claim7
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58dSk
theorem walk_shortcut {W : Type*} (B : SimpleGraph W) {u v : W} (w : B.Walk u v)
    (hw : w.length = B.dist u v) (i j : ℕ) (hij : i + 2 ≤ j) (hj : j ≤ w.length) :
    ¬ B.Adj (w.getVert i) (w.getVert j) := by
  intro h
  have := B.dist_le ((w.take i).append (SimpleGraph.Walk.cons h (w.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length] at this
  omega
theorem path_of_reach {V : Type*} (H : SimpleGraph V) (X : Set V) {u v : V} (hu : u ∈ X)
    (hv : v ∈ X) (hr : (H.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ p : List V, IsInducedPath H p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ z ∈ p, z ∈ X := by
  obtain ⟨w, hw⟩ := hr.exists_walk_length_eq_dist
  have hlen : (w.support.map Subtype.val).length = w.length + 1 := by simp
  have hget : ∀ (i : ℕ) (hi : i < (w.support.map Subtype.val).length),
      (w.support.map Subtype.val)[i] = (w.getVert i).val := by
    intro i hi
    rw [List.getElem_map, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
  refine ⟨w.support.map Subtype.val, ⟨List.ne_nil_of_length_pos (by rw [hlen]; omega), ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact List.Nodup.map Subtype.val_injective (w.isPath_of_length_eq_dist hw).support_nodup
  · intro i j
    simp only [List.get_eq_getElem]
    rw [hget i.1 i.2, hget j.1 j.2]
    have hi : i.1 < w.length + 1 := hlen ▸ i.2
    have hj : j.1 < w.length + 1 := hlen ▸ j.2
    constructor
    · intro hadj
      have hadj' : (H.induce X).Adj (w.getVert i.1) (w.getVert j.1) := hadj
      by_contra hne
      push Not at hne
      rcases lt_trichotomy i.1 j.1 with h | h | h
      · exact walk_shortcut _ w hw i.1 j.1 (by omega) (by omega) hadj'
      · rw [h] at hadj'; exact (H.induce X).irrefl hadj'
      · exact walk_shortcut _ w hw j.1 i.1 (by omega) (by omega) hadj'.symm
    · rintro (h | h)
      · have := w.adj_getVert_succ (i := i.1) (by omega)
        rw [h] at this; exact this
      · have := w.adj_getVert_succ (i := j.1) (by omega)
        rw [h] at this; exact this.symm
  · cases w <;> simp
  · rw [List.getLast?_eq_getElem?, hlen]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by omega), hget _ (by omega)]
    simp
  · intro z hz
    simp only [List.mem_map] at hz
    obtain ⟨a, _, rfl⟩ := hz
    exact a.2
theorem consec {V : Type*} {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) (i : ℕ)
    (h : i + 1 < P.length) : G.Adj P[i] P[i+1] := by
  have := (hP.2.2 ⟨i, by omega⟩ ⟨i+1, h⟩).2 (Or.inl rfl)
  simpa using this
theorem reach_idx {V : Type*} (G : SimpleGraph V) (S : Set V) (l : List V)
    (hadj : ∀ i (h : i + 1 < l.length), G.Adj l[i] l[i+1]) (hS : ∀ z ∈ l, z ∈ S)
    (h0 : 0 < l.length) : ∀ k (hk : k < l.length),
    (G.induce S).Reachable ⟨l[0], hS _ (List.getElem_mem h0)⟩ ⟨l[k], hS _ (List.getElem_mem hk)⟩ := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    show G.Adj l[k] l[k+1]
    exact hadj k hk
theorem conn_of_idx {V : Type*} (G : SimpleGraph V) (l : List V)
    (hadj : ∀ i (h : i + 1 < l.length), G.Adj l[i] l[i+1]) :
    IsConnectedSet G {z | z ∈ l} := by
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  have h0 : 0 < l.length := by omega
  exact (reach_idx G _ l hadj (fun z hz => hz) h0 i hi).symm.trans
    (reach_idx G _ l hadj (fun z hz => hz) h0 j hj)
theorem local_mono {W V : Type*} (J : SimpleGraph W) (S : W → W → Set V) (N : W → Set V)
    {X Y : Set V} (hXY : X ⊆ Y) (hY : IsLocal J S N Y) : IsLocal J S N X := by
  rcases hY with ⟨v, hv⟩ | ⟨u, v, huv, h⟩
  · exact Or.inl ⟨v, hXY.trans hv⟩
  · exact Or.inr ⟨u, v, huv, hXY.trans h⟩
theorem reverse_path {V : Type*} {G : SimpleGraph V} {P : List V} (hP : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  refine ⟨by simpa using hP.1, List.nodup_reverse.mpr hP.2.1, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hP.2.2 ⟨P.length - 1 - i.1, by omega⟩ ⟨P.length - 1 - j.1, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega
theorem mem_split {V : Type*} {P : List V} (h2 : 2 ≤ P.length) (z : V) (hz : z ∈ P) :
    z ∈ P.dropLast ∨ z ∈ P.tail := by
  rcases P with _ | ⟨a, t⟩
  · simp at h2
  rcases t with _ | ⟨b, t⟩
  · simp at h2
  simp only [List.mem_cons] at hz
  rcases hz with rfl | hz
  · left; simp
  · right; simpa using hz
theorem attach_split {V : Type*} (G : SimpleGraph V) (Z : Set V) {P : List V} (h2 : 2 ≤ P.length) :
    attachments G {z | z ∈ P} Z ⊆
      attachments G {z | z ∈ P.dropLast} Z ∪ attachments G {z | z ∈ P.tail} Z := by
  rintro x ⟨hxZ, f, hf, hfx⟩
  rcases mem_split h2 f hf with h | h
  · exact Or.inl ⟨hxZ, f, h, hfx⟩
  · exact Or.inr ⟨hxZ, f, h, hfx⟩
theorem attach_mono {V : Type*} (G : SimpleGraph V) (Z : Set V) {A B : Set V} (h : A ⊆ B) :
    attachments G A Z ⊆ attachments G B Z := by
  rintro x ⟨hxZ, f, hf, hfx⟩; exact ⟨hxZ, f, h hf, hfx⟩
theorem appS_symm {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {R : W → W → List V}
    (hR : IsAppearance J G R) {u v : W} (huv : J.Adj u v) : appS R v u = appS R u v := by
  ext y; simp [appS, (hR.1 u v huv).2]
theorem main_step {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (P : List V)
    (hP : IsInducedPath G P) (hP2 : 2 ≤ P.length) (hPd : ∀ z ∈ P, z ∉ appVerts J R)
    (hnm : ∀ z ∈ P, ¬ IsMajor J G (appS R) (appN J R) z)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P} (appVerts J R)))
    (hl1 : IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P.dropLast} (appVerts J R)))
    (hl2 : IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P.tail} (appVerts J R))) :
    ∃ Q : List V, IsInducedPath G Q ∧ (∀ z ∈ Q, z ∈ P) ∧ SPGT.S58.Outcome58 J G R Q := by
  have hsplit := attach_split G (appVerts J R) hP2
  have hPr : IsInducedPath G P.reverse := reverse_path hP
  have hPr2 : 2 ≤ P.reverse.length := by simpa using hP2
  have hPrd : ∀ z ∈ P.reverse, z ∉ appVerts J R := fun z hz => hPd z (List.mem_reverse.mp hz)
  have hPrm : ∀ z ∈ P.reverse, ¬ IsMajor J G (appS R) (appN J R) z :=
    fun z hz => hnm z (List.mem_reverse.mp hz)
  have hset : {z | z ∈ P.reverse} = {z | z ∈ P} := by ext z; simp
  have hPrl : ¬ IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ P.reverse} (appVerts J R)) := by
    rw [hset]; exact hnl
  have hd : {z | z ∈ P.reverse.dropLast} = {z | z ∈ P.tail} := by
    ext z; simp [List.dropLast_reverse]
  have ht : {z | z ∈ P.reverse.tail} = {z | z ∈ P.dropLast} := by
    ext z; simp [List.tail_reverse]
  have hself : ∀ Q, (∀ z ∈ Q, z ∈ P) → SPGT.S58.Outcome58 J G R Q → IsInducedPath G Q →
      ∃ Q : List V, IsInducedPath G Q ∧ (∀ z ∈ Q, z ∈ P) ∧ SPGT.S58.Outcome58 J G R Q :=
    fun Q h1 h2 h3 => ⟨Q, h3, h1, h2⟩
  rcases hl1 with ⟨u, hu⟩ | ⟨a, b, hab, hab1⟩ <;> rcases hl2 with ⟨w, hw⟩ | ⟨c, d, hcd, hcd2⟩
  · 
    by_cases huw : u = w
    · subst huw
      exact absurd (Or.inl ⟨u, hsplit.trans (Set.union_subset hu hw)⟩) hnl
    by_cases hadj : J.Adj u w
    · rcases SPGT.S58.crst_5_8_claim4b G hG J hJ R hR P hP hP2 hPd hnm hnl u w hadj hu hw with h | h
      · exact hself P (fun z hz => hz) h hP
      · exact hself P.reverse (fun z hz => List.mem_reverse.mp hz) h hPr
    · exact hself P (fun z hz => hz)
        (SPGT.S58.crst_5_8_claim3 G hG J hJ R hR P hP hP2 hPd hnm hnl u w huw hadj hu hw) hP
  · exact hself P (fun z hz => hz)
      (SPGT.S58.crst_5_8_claim6 G hG J hJ R hR P hP hP2 hPd hnm hnl u c d hcd hu hcd2) hP
  · refine hself P.reverse (fun z hz => List.mem_reverse.mp hz) ?_ hPr
    refine SPGT.S58.crst_5_8_claim6 G hG J hJ R hR P.reverse hPr hPr2 hPrd hPrm hPrl w a b hab ?_ ?_
    · rw [hd]; exact hw
    · rw [ht]; exact hab1
  · by_cases hs : s(a, b) = s(c, d)
    · have hS : appS R c d = appS R a b := by
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact appS_symm hR hab
      exact absurd (Or.inr ⟨a, b, hab, hsplit.trans (Set.union_subset hab1 (hS ▸ hcd2))⟩) hnl
    · exact hself P (fun z hz => hz)
        (SPGT.S58.crst_5_8_claim7 G hG J hJ R hR P hP hP2 hPd hnm hnl a b c d hab hcd hs hab1 hcd2) hP
end S58dSk
open S58dSk
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (F : Set V)
    (hFc : IsConnectedSet G F) (hFd : ∀ f ∈ F, f ∉ appVerts J R)
    (hnl : ¬ IsLocal J (appS R) (appN J R) (attachments G F (appVerts J R)))
    (hnm : ∀ f ∈ F, ¬ IsMajor J G (appS R) (appN J R) f) :
    ∃ P : List V, IsInducedPath G P ∧ (∀ z ∈ P, z ∈ F) ∧ ∃ p₁ p₂ : V,
      P.head? = some p₁ ∧ P.getLast? = some p₂ ∧
      ((∃ c₁ c₂, IsHVertex J R c₁ ∧ IsHVertex J R c₂ ∧
          ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b) ∧
          (∀ x ∈ HDelta J R c₁, G.Adj p₁ x) ∧ (∀ x ∈ HDelta J R c₂, G.Adj p₂ x) ∧
          ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
            (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂)) ∨
       (∃ b₁ b₂ r₁ r₂, J.Adj b₁ b₂ ∧ (R b₁ b₂).head? = some r₁ ∧ (R b₁ b₂).getLast? = some r₂ ∧
          (((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) ∨
           ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              P.length % 2 = (R b₁ b₂).length % 2) ∨
           (p₁ = p₂ ∧ (∀ x, x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ → x ≠ r₁ → x ≠ r₂ → G.Adj p₁ x) ∧
              (∀ x ∈ appVerts J R, G.Adj p₁ x →
                x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ ∨ x ∈ R b₁ b₂) ∧
              Even ((R b₁ b₂).length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              Even (P.length - 1))))) := by
  classical
  suffices h : ∃ P : List V, IsInducedPath G P ∧ (∀ z ∈ P, z ∈ F) ∧ SPGT.S58.Outcome58 J G R P by
    obtain ⟨P, h1, h2, h3⟩ := h
    exact ⟨P, h1, h2, h3⟩
  let good : Finset V → Prop := fun F' => (∀ z ∈ F', z ∈ F) ∧ F'.Nonempty ∧
    IsConnectedSet G (↑F' : Set V) ∧
    ¬ IsLocal J (appS R) (appN J R) (attachments G (↑F' : Set V) (appVerts J R))
  have hFne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hnl
    refine Or.inr ?_
    obtain ⟨⟨⟨u, v⟩, huv⟩⟩ : Nonempty {p : W × W // J.Adj p.1 p.2} := by
      have h4 := hJ.1
      by_contra hne
      rw [not_nonempty_iff] at hne
      have hc := hJ.2 ∅ (by simp)
      obtain ⟨x, y, hxy⟩ : ∃ x y : W, x ≠ y := by
        have : 1 < Fintype.card W := by omega
        exact Fintype.one_lt_card_iff_nontrivial.mp this |>.exists_pair_ne
      have hx : x ∈ ((↑(∅ : Finset W) : Set W)ᶜ) := by simp
      have hy : y ∈ ((↑(∅ : Finset W) : Set W)ᶜ) := by simp
      obtain ⟨wk⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
      cases wk with
      | nil => exact hxy rfl
      | cons h _ => exact hne.false ⟨(_, _), h⟩
    refine ⟨u, v, huv, ?_⟩
    rintro z ⟨_, f, hf, _⟩
    rw [h] at hf; exact hf.elim
  have hgoodF : good F.toFinset := by
    refine ⟨fun z hz => by simpa using hz, by simpa using hFne, by simpa using hFc, by simpa using hnl⟩
  have hex : ∃ k, ∃ F' : Finset V, good F' ∧ F'.card = k := ⟨_, _, hgoodF, rfl⟩
  obtain ⟨F0, hg0, hc0⟩ := Nat.find_spec hex
  have hmin : ∀ F' : Finset V, good F' → F0.card ≤ F'.card := by
    intro F' hF'
    rw [hc0]; exact Nat.find_min' hex ⟨F', hF', rfl⟩
  obtain ⟨hF0F, hF0ne, hF0c, hF0nl⟩ := hg0
  by_cases h1 : F0.card = 1
  · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
    have hyF : y ∈ F := hF0F y (by simp [hy])
    have hset : ((↑F0 : Set V)) = {y} := by rw [hy]; simp
    have hout := SPGT.S58.crst_5_8_single G hG J hJ R hR y (hFd y hyF)
      (by rw [hset] at hF0nl; exact hF0nl) (hnm y hyF)
    refine ⟨[y], ⟨by simp, by simp, ?_⟩, by simpa using hyF, hout⟩
    intro i j
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    simp only [List.length_singleton] at hi hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp
  have h2 : 2 ≤ F0.card := by
    have := Finset.card_pos.mpr hF0ne; omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hnl12⟩ := SPGT.S58.crst_5_8_claim1 G J hJ R hR
    (attachments G (↑F0 : Set V) (appVerts J R)) (fun x hx => hx.1) hF0nl
  obtain ⟨_, a, ha, hax⟩ := hx₁
  obtain ⟨_, b, hb, hbx⟩ := hx₂
  obtain ⟨P, hP, hPa, hPb, hPF0⟩ := path_of_reach G (↑F0 : Set V) ha hb (hF0c a ha b hb)
  have hcoeP : ((↑P.toFinset : Set V)) = {z | z ∈ P} := by ext z; simp
  have hconnP : ∀ Q : List V, IsInducedPath G Q → IsConnectedSet G {z | z ∈ Q} :=
    fun Q hQ => conn_of_idx G Q (fun i h => consec hQ i h)
  have hgoodP : good P.toFinset := by
    refine ⟨fun z hz => hF0F z (hPF0 z (by simpa using hz)), ?_, by rw [hcoeP]; exact hconnP P hP, ?_⟩
    · rcases P with _ | ⟨p, t⟩
      · simp at hPa
      · exact ⟨p, by simp⟩
    · intro hloc
      apply hnl12
      refine local_mono J _ _ ?_ hloc
      intro x hx
      rcases hx with rfl | rfl
      · refine ⟨‹_›, a, ?_, hax⟩
        rcases P with _ | ⟨p, t⟩
        · simp at hPa
        · simp at hPa; subst hPa; simp
      · refine ⟨‹_›, b, ?_, hbx⟩
        have := List.mem_of_getLast? hPb
        simpa using this
  have hcard := hmin _ hgoodP
  have hsub : P.toFinset ⊆ F0 := fun z hz => hPF0 z (by simpa using hz)
  have heq : P.toFinset = F0 := Finset.eq_of_subset_of_card_le hsub hcard
  have hlen : P.toFinset.card = P.length := List.toFinset_card_of_nodup hP.2.1
  have hP2 : 2 ≤ P.length := by rw [← hlen, heq]; exact h2
  have hcoe0 : ((↑F0 : Set V)) = {z | z ∈ P} := by rw [← heq, hcoeP]
  have hPF : ∀ z ∈ P, z ∈ F := fun z hz => hF0F z (hPF0 z hz)
  have hsubloc : ∀ Q : List V, (∀ z ∈ Q, z ∈ P) → Q ≠ [] → Q.length < P.length →
      IsConnectedSet G {z | z ∈ Q} →
      IsLocal J (appS R) (appN J R) (attachments G {z | z ∈ Q} (appVerts J R)) := by
    intro Q hQP hQne hQlen hQc
    by_contra hcon
    have hgQ : good Q.toFinset := by
      refine ⟨fun z hz => hPF z (hQP z (by simpa using hz)), ?_, ?_, ?_⟩
      · rcases Q with _ | ⟨q, t⟩
        · exact absurd rfl hQne
        · exact ⟨q, by simp⟩
      · have : ((↑Q.toFinset : Set V)) = {z | z ∈ Q} := by ext z; simp
        rw [this]; exact hQc
      · have : ((↑Q.toFinset : Set V)) = {z | z ∈ Q} := by ext z; simp
        rw [this]; exact hcon
    have := hmin _ hgQ
    have := List.toFinset_card_le Q
    rw [← heq, hlen] at *
    omega
  have hl1 := hsubloc P.dropLast (fun z hz => List.mem_of_mem_dropLast hz)
    (by intro h; have := congrArg List.length h; simp at this; omega)
    (by simp; omega)
    (conn_of_idx G _ (fun i h => by
      simp only [List.getElem_dropLast]
      exact consec hP i (by simp at h; omega)))
  have hl2 := hsubloc P.tail (fun z hz => List.mem_of_mem_tail hz)
    (by intro h; have := congrArg List.length h; simp at this; omega)
    (by simp; omega)
    (conn_of_idx G _ (fun i h => by
      simp only [List.getElem_tail]
      exact consec hP (i+1) (by simp at h; omega)))
  obtain ⟨Q, hQ, hQP, hout⟩ := main_step G hG J hJ R hR P hP hP2
    (fun z hz => hFd z (hPF z hz)) (fun z hz => hnm z (hPF z hz))
    (by rw [← hcoe0]; exact hF0nl) hl1 hl2
  exact ⟨Q, hQ, fun z hz => hPF z (hQP z hz), hout⟩
