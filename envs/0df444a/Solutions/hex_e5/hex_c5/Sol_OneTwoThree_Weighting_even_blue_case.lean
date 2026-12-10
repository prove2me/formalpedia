-- Prove2me | solution 1 for OneTwoThree.Weighting.even_blue_case
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T03:04:18.291708+00:00
-- url     : https://prove2.me/submissions/e53ec396-d18e-4b2b-81fc-7c1decbc921d

import Mathlib
import Definitions.hex_e6.hex_4f.Def_OneTwoThree_Weighting_Setting
import Theorems.hex_7f.hex_d2.Thm_OneTwoThree_Weighting_lemma_7
import Theorems.hex_aa.hex_dd.Thm_OneTwoThree_Weighting_lemma_8
import Theorems.hex_58.hex_08.Thm_OneTwoThree_Weighting_lemma_9

open Finset SimpleGraph OneTwoThree.Weighting

namespace OneTwoThreePortEvenBlue

private lemma exists_neighbor_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a : V} (hdeg : 2 ≤ G.degree v) :
    ∃ w : V, G.Adj v w ∧ w ≠ a := by
  have hcard : 1 ≤ #(G.neighborFinset v \ {a}) := by
    have h1 := Finset.le_card_sdiff ({a} : Finset V) (G.neighborFinset v)
    rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at h1
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset v \ {a}))
  rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_singleton] at hw
  exact ⟨w, hw.1, hw.2⟩

private lemma exists_neighbor_ne_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v a b : V} (hdeg : 3 ≤ G.degree v) :
    ∃ w : V, G.Adj v w ∧ w ≠ a ∧ w ≠ b := by
  have hcard : 1 ≤ #(G.neighborFinset v \ {a, b}) := by
    have h1 := Finset.le_card_sdiff ({a, b} : Finset V) (G.neighborFinset v)
    have h2 : #({a, b} : Finset V) ≤ 2 := Finset.card_le_two
    rw [G.card_neighborFinset_eq_degree] at h1
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #(G.neighborFinset v \ {a, b}))
  rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact ⟨w, hw.1, hw.2.1, hw.2.2⟩

private lemma insert_left_goodPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {vDel vIns : V} (hne : vDel ≠ vIns)
    {R B : Finset V} (hRB : IsGoodPartition G ({vDel, vIns} : Finset V)ᶜ R B)
    (hR_empty : G.neighborFinset vIns ∩ R = ∅)
    (hB_nonempty : (G.neighborFinset vIns ∩ B).Nonempty) :
    IsGoodPartition G ({vDel} : Finset V)ᶜ (insert vIns R) B ∧
      (G.induce ({vDel}ᶜ : Set V)).Connected := by
  rcases hRB with ⟨hdisj, hunion, hRind, hconn, hBeven⟩
  have hvIns_notR : vIns ∉ R := fun h => by
    have : vIns ∈ R ∪ B := Finset.mem_union_left B h; rw [hunion] at this; simp at this
  have hvIns_notB : vIns ∉ B := fun h => by
    have : vIns ∈ R ∪ B := Finset.mem_union_right R h; rw [hunion] at this; simp at this
  have hdisj' : Disjoint (insert vIns R) B := Finset.disjoint_insert_left.mpr ⟨hvIns_notB, hdisj⟩
  have hunion' : insert vIns R ∪ B = ({vDel} : Finset V)ᶜ := by
    ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_compl, Finset.mem_singleton]
    constructor
    · rintro ((rfl | huR) | huB)
      · exact hne.symm
      · have : u ∈ ({vDel, vIns} : Finset V)ᶜ := hunion ▸ Finset.mem_union_left B huR
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this.1
      · have : u ∈ ({vDel, vIns} : Finset V)ᶜ := hunion ▸ Finset.mem_union_right R huB
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this.1
    · intro hu
      by_cases huv : u = vIns
      · exact Or.inl (Or.inl huv)
      · have hmem : u ∈ R ∪ B := by rw [hunion]; simp [hu, huv]
        rcases Finset.mem_union.mp hmem with hR | hB
        · exact Or.inl (Or.inr hR)
        · exact Or.inr hB
  have hRind' : G.IsIndepSet ((insert vIns R : Finset V) : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
    refine ⟨hRind, fun r hr _ => ?_⟩
    have hna : ¬ G.Adj vIns r := fun hadj => by
      have hm : r ∈ G.neighborFinset vIns ∩ R :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset vIns r).mpr hadj, Finset.mem_coe.mp hr⟩
      rw [hR_empty] at hm; exact Finset.notMem_empty r hm
    exact ⟨hna, fun h => hna h.symm⟩
  have hconn' : ((G.between ((insert vIns R : Finset V) : Set V) (B : Set V)).induce
      ((insert vIns R ∪ B : Finset V) : Set V)).Connected := by
    obtain ⟨b₀, hb₀⟩ := hB_nonempty
    rw [Finset.mem_inter, G.mem_neighborFinset] at hb₀
    have hsub : R ∪ B ⊆ insert vIns R ∪ B :=
      Finset.union_subset_union_left (Finset.subset_insert vIns R)
    let H := (G.between ((insert vIns R : Finset V) : Set V) (B : Set V)).induce
      ((insert vIns R ∪ B : Finset V) : Set V)
    let φ : (G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V) →g H :=
      { toFun := fun u => ⟨u.1, Finset.mem_coe.mpr (hsub (Finset.mem_coe.mp u.2))⟩
        map_rel' := fun {u v} huv => by
          refine ⟨huv.1, ?_⟩
          rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
          · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp huR)), hvB⟩
          · exact Or.inr ⟨huB, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hvR))⟩ }
    have hb₀_in : b₀ ∈ ((insert vIns R ∪ B : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_union_right _ hb₀.2)
    have hb₀_in0 : b₀ ∈ ((R ∪ B : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_union_right _ hb₀.2)
    refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨b₀, hb₀_in⟩⟩
    have hreach : ∀ w : ↥((insert vIns R ∪ B : Finset V) : Set V), H.Reachable w ⟨b₀, hb₀_in⟩ := by
      rintro ⟨w, hw⟩
      by_cases hwv : w = vIns
      · subst hwv
        exact SimpleGraph.Adj.reachable ⟨hb₀.1, Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_self w R), hb₀.2⟩⟩
      · have hw_del : w ≠ vDel := by
          have := hunion' ▸ Finset.mem_coe.mp hw; simpa using this
        have hw0 : w ∈ ((R ∪ B : Finset V) : Set V) := by
          rw [Finset.mem_coe, hunion]; simp [hw_del, hwv]
        exact (hconn ⟨w, hw0⟩ ⟨b₀, hb₀_in0⟩).map φ
    exact (hreach a).trans (hreach b).symm
  refine ⟨⟨hdisj', hunion', hRind', hconn', hBeven⟩, ?_⟩
  let ψ : (G.between ((insert vIns R : Finset V) : Set V) (B : Set V)).induce
      ((insert vIns R ∪ B : Finset V) : Set V) →g G.induce ({vDel}ᶜ : Set V) :=
    { toFun := fun u => ⟨u.1, by
        have h : u.1 ∈ ({vDel} : Finset V)ᶜ := by rw [← hunion']; exact Finset.mem_coe.mp u.2
        simpa using h⟩
      map_rel' := fun h => h.1 }
  refine @SimpleGraph.Connected.mk _ (G.induce ({vDel}ᶜ : Set V)) (fun a b => ?_) ⟨⟨vIns, hne.symm⟩⟩
  have ha : a.1 ∈ ((insert vIns R ∪ B : Finset V) : Set V) := by
    rw [Finset.mem_coe, hunion']; simp only [Finset.mem_compl, Finset.mem_singleton]; exact a.2
  have hb : b.1 ∈ ((insert vIns R ∪ B : Finset V) : Set V) := by
    rw [Finset.mem_coe, hunion']; simp only [Finset.mem_compl, Finset.mem_singleton]; exact b.2
  simpa [ψ] using (hconn' ⟨a.1, ha⟩ ⟨b.1, hb⟩).map ψ

private lemma even_blue_case_one_a {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    {R B : Finset V} (hRB : IsGoodPartition G ({x, y} : Finset V)ᶜ R B)
    (hxR : (G.neighborFinset x ∩ R).Nonempty) (hyR : (G.neighborFinset y ∩ R).Nonempty) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  rcases hRB with ⟨hdisj, hunion, hRind, hconn, hBeven⟩
  have hx_notR : x ∉ R := fun h => by have := hunion ▸ Finset.mem_union_left B h; simp at this
  have hy_notR : y ∉ R := fun h => by have := hunion ▸ Finset.mem_union_left B h; simp at this
  have hx_notB : x ∉ B := fun h => by have := hunion ▸ Finset.mem_union_right R h; simp at this
  have hy_notB : y ∉ B := fun h => by have := hunion ▸ Finset.mem_union_right R h; simp at this
  let B' : Finset V := insert x (insert y B)
  have hdisj' : Disjoint R B' :=
    Finset.disjoint_insert_right.mpr ⟨hx_notR, Finset.disjoint_insert_right.mpr ⟨hy_notR, hdisj⟩⟩
  have hunion' : R ∪ B' = univ := by
    ext u; simp only [B', Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hux : u = x
    · exact Or.inr (Or.inl hux)
    · by_cases huy : u = y
      · exact Or.inr (Or.inr (Or.inl huy))
      · have hmem : u ∈ R ∪ B := by rw [hunion]; simp [hux, huy]
        rcases Finset.mem_union.mp hmem with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
  have hBeven' : Even #B' := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hx_notB]), Finset.card_insert_of_notMem hy_notB]
    exact hBeven.add ⟨1, rfl⟩
  have hconn' : ((G.between (R : Set V) (B' : Set V)).induce ((R ∪ B' : Finset V) : Set V)).Connected := by
    obtain ⟨rx, hrx⟩ := hxR; rw [Finset.mem_inter, G.mem_neighborFinset] at hrx
    obtain ⟨ry, hry⟩ := hyR; rw [Finset.mem_inter, G.mem_neighborFinset] at hry
    let H := (G.between (R : Set V) (B' : Set V)).induce ((R ∪ B' : Finset V) : Set V)
    let φ : (G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V) →g H :=
      { toFun := fun u => ⟨u.1, by rw [Finset.mem_coe, hunion']; simp⟩
        map_rel' := fun {u v} huv => by
          refine ⟨huv.1, ?_⟩
          rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
          · exact Or.inl ⟨huR, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp hvB)))⟩
          · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp huB))), hvR⟩ }
    have hrx_in : rx ∈ ((R ∪ B' : Finset V) : Set V) := by rw [Finset.mem_coe, hunion']; simp
    have hrx_in0 : rx ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left B hrx.2)
    have hry_in0 : ry ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left B hry.2)
    refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨rx, hrx_in⟩⟩
    have hreach : ∀ v : ↥((R ∪ B' : Finset V) : Set V), H.Reachable v ⟨rx, hrx_in⟩ := by
      rintro ⟨v, hv⟩
      by_cases hvx : v = x
      · subst hvx
        exact SimpleGraph.Adj.reachable ⟨hrx.1, Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self v _), hrx.2⟩⟩
      · by_cases hvy : v = y
        · subst hvy
          have h1 : H.Reachable ⟨v, hv⟩ ⟨ry, by rw [Finset.mem_coe, hunion']; simp⟩ :=
            SimpleGraph.Adj.reachable ⟨hry.1, Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self v B)), hry.2⟩⟩
          exact h1.trans ((hconn ⟨ry, hry_in0⟩ ⟨rx, hrx_in0⟩).map φ)
        · have hv0 : v ∈ ((R ∪ B : Finset V) : Set V) := by rw [Finset.mem_coe, hunion]; simp [hvx, hvy]
          exact (hconn ⟨v, hv0⟩ ⟨rx, hrx_in0⟩).map φ
    exact (hreach a).trans (hreach b).symm
  have hG_conn : G.Connected := by
    let ψ : (G.between (R : Set V) (B' : Set V)).induce ((R ∪ B' : Finset V) : Set V) →g G :=
      { toFun := Subtype.val, map_rel' := fun h => h.1 }
    refine @SimpleGraph.Connected.mk _ G (fun a b => ?_) ⟨x⟩
    have ha : a ∈ ((R ∪ B' : Finset V) : Set V) := by rw [Finset.mem_coe, hunion']; simp
    have hb : b ∈ ((R ∪ B' : Finset V) : Set V) := by rw [Finset.mem_coe, hunion']; simp
    exact (hconn' ⟨a, ha⟩ ⟨b, hb⟩).map ψ
  obtain ⟨ω, h1, h2, _⟩ := OneTwoThree.Weighting.lemma_7 G hG_conn R B' ⟨hdisj', hunion', hRind, hconn', hBeven'⟩
  exact ⟨ω, h1, h2⟩

private lemma even_blue_case_two_d {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (hdeg_y : 2 ≤ G.degree y) {R B : Finset V} (hRB : IsGoodPartition G ({x, y} : Finset V)ᶜ R B)
    (hxR_empty : G.neighborFinset x ∩ R = ∅) (hyB_empty : G.neighborFinset y ∩ B = ∅)
    (hy_odd : Odd (G.degree y)) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  rcases hRB with ⟨hdisj, hunion, hRind, hconn, hBeven⟩
  have hdeg_y3 : 3 ≤ G.degree y := by obtain ⟨k, hk⟩ := hy_odd; omega
  have hx_notR : x ∉ R := fun h => by have := hunion ▸ Finset.mem_union_left B h; simp at this
  have hy_notR : y ∉ R := fun h => by have := hunion ▸ Finset.mem_union_left B h; simp at this
  have hx_notB : x ∉ B := fun h => by have := hunion ▸ Finset.mem_union_right R h; simp at this
  have hy_notB : y ∉ B := fun h => by have := hunion ▸ Finset.mem_union_right R h; simp at this
  obtain ⟨zy, hzyN, hzy_x⟩ := exists_neighbor_ne (G := G) (v := y) (a := x) hdeg_y
  have hzy_y : zy ≠ y := hzyN.ne.symm
  have hzy_R : zy ∈ R := by
    have hmem : zy ∈ R ∪ B := by rw [hunion]; simp [hzy_x, hzy_y]
    exact (Finset.mem_union.mp hmem).resolve_right fun hB => by
      have hm : zy ∈ G.neighborFinset y ∩ B := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y zy).mpr hzyN, hB⟩
      rw [hyB_empty] at hm; exact Finset.notMem_empty zy hm
  have hxz_nadj : ¬ G.Adj x zy := fun hadj => by
    have hm : zy ∈ G.neighborFinset x ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x zy).mpr hadj, hzy_R⟩
    rw [hxR_empty] at hm; exact Finset.notMem_empty zy hm
  have hxz_ne : x ≠ zy := fun h => hx_notR (h ▸ hzy_R)
  -- Auxiliary graph Gtilde: remove {x, y} and {y, zy}, add {x, zy}
  let Gtilde : SimpleGraph V :=
    { Adj := fun u v => (G.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(y, zy)) ∨ s(u, v) = s(x, zy)
      symm := ⟨fun {u v} h => by simpa only [Sym2.eq_swap, G.adj_comm] using h⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨hG, _⟩ | hadd
        · exact G.loopless.irrefl u hG
        · rw [Sym2.eq_iff] at hadd; rcases hadd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxz_ne rfl⟩ }
  let Btilde : Finset V := insert x (insert y B)
  have hdisj_t : Disjoint R Btilde :=
    Finset.disjoint_insert_right.mpr ⟨hx_notR, Finset.disjoint_insert_right.mpr ⟨hy_notR, hdisj⟩⟩
  have hunion_t : R ∪ Btilde = univ := by
    ext u; simp only [Btilde, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hux : u = x
    · exact Or.inr (Or.inl hux)
    · by_cases huy : u = y
      · exact Or.inr (Or.inr (Or.inl huy))
      · have hmem : u ∈ R ∪ B := by rw [hunion]; simp [hux, huy]
        rcases Finset.mem_union.mp hmem with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
  have hBeven_t : Even #Btilde := by
    rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hx_notB]), Finset.card_insert_of_notMem hy_notB]
    exact hBeven.add ⟨1, rfl⟩
  have hRind_t : Gtilde.IsIndepSet (R : Set V) := fun u hu v hv huv hadj => by
    rcases hadj with ⟨hG, _⟩ | hadd
    · exact hRind hu hv huv hG
    · rw [Sym2.eq_iff] at hadd
      rcases hadd with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hx_notR (Finset.mem_coe.mp hu)
      · exact hx_notR (Finset.mem_coe.mp hv)
  have hconn_t : ((Gtilde.between (R : Set V) (Btilde : Set V)).induce
      ((R ∪ Btilde : Finset V) : Set V)).Connected := by
    let H := (Gtilde.between (R : Set V) (Btilde : Set V)).induce ((R ∪ Btilde : Finset V) : Set V)
    let φ : (G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V) →g H :=
      { toFun := fun u => ⟨u.1, by rw [Finset.mem_coe, hunion_t]; simp⟩
        map_rel' := fun {u v} huv => by
          have hu_pair : u.1 ≠ x ∧ u.1 ≠ y := by
            have h : u.1 ∈ ({x, y} : Finset V)ᶜ := by rw [← hunion]; exact Finset.mem_coe.mp u.2
            simpa using h
          have hv_pair : v.1 ≠ x ∧ v.1 ≠ y := by
            have h : v.1 ∈ ({x, y} : Finset V)ᶜ := by rw [← hunion]; exact Finset.mem_coe.mp v.2
            simpa using h
          have hne_xy : s(u.1, v.1) ≠ s(x, y) := fun h => by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hu_pair.1 h1
            · exact hu_pair.2 h1
          have hne_yz : s(u.1, v.1) ≠ s(y, zy) := fun h => by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu_pair.2 h1
            · exact hv_pair.2 h2
          refine ⟨Or.inl ⟨huv.1, hne_xy, hne_yz⟩, ?_⟩
          rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
          · exact Or.inl ⟨huR, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp hvB)))⟩
          · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp huB))), hvR⟩ }
    have hzy_in : zy ∈ ((R ∪ Btilde : Finset V) : Set V) := by rw [Finset.mem_coe, hunion_t]; simp
    have hzy_in0 : zy ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left B hzy_R)
    refine @SimpleGraph.Connected.mk _ H (fun a b => ?_) ⟨⟨zy, hzy_in⟩⟩
    have hreach : ∀ v : ↥((R ∪ Btilde : Finset V) : Set V), H.Reachable v ⟨zy, hzy_in⟩ := by
      rintro ⟨v, hv⟩
      by_cases hvx : v = x
      · subst hvx
        exact SimpleGraph.Adj.reachable ⟨Or.inr rfl, Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self v _), hzy_R⟩⟩
      · by_cases hvy : v = y
        · subst hvy
          obtain ⟨r', hr'N, hr'_x, hr'_zy⟩ := exists_neighbor_ne_pair (G := G) (v := v) (a := x) (b := zy) hdeg_y3
          have hr'_y : r' ≠ v := hr'N.ne.symm
          have hr'_R : r' ∈ R := by
            have hmem : r' ∈ R ∪ B := by rw [hunion]; simp [hr'_x, hr'_y]
            exact (Finset.mem_union.mp hmem).resolve_right fun hB => by
              have hm : r' ∈ G.neighborFinset v ∩ B := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v r').mpr hr'N, hB⟩
              rw [hyB_empty] at hm; exact Finset.notMem_empty r' hm
          have hne_xy : s(v, r') ≠ s(x, v) := fun h => by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hxy.ne h1.symm
            · exact hr'_x h2
          have hne_yz : s(v, r') ≠ s(v, zy) := fun h => by
            rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hr'_zy h2
            · exact hzy_y h1.symm
          have hr'_in0 : r' ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left B hr'_R)
          have h1 : H.Reachable ⟨v, hv⟩ ⟨r', by rw [Finset.mem_coe, hunion_t]; simp⟩ :=
            SimpleGraph.Adj.reachable ⟨Or.inl ⟨hr'N, hne_xy, hne_yz⟩,
              Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self v B)), hr'_R⟩⟩
          exact h1.trans ((hconn ⟨r', hr'_in0⟩ ⟨zy, hzy_in0⟩).map φ)
        · have hv0 : v ∈ ((R ∪ B : Finset V) : Set V) := by rw [Finset.mem_coe, hunion]; simp [hvx, hvy]
          exact (hconn ⟨v, hv0⟩ ⟨zy, hzy_in0⟩).map φ
    exact (hreach a).trans (hreach b).symm
  have hGtilde_conn : Gtilde.Connected := by
    let ψ : (Gtilde.between (R : Set V) (Btilde : Set V)).induce ((R ∪ Btilde : Finset V) : Set V) →g Gtilde :=
      { toFun := Subtype.val, map_rel' := fun h => h.1 }
    refine @SimpleGraph.Connected.mk _ Gtilde (fun a b => ?_) ⟨x⟩
    have ha : a ∈ ((R ∪ Btilde : Finset V) : Set V) := by rw [Finset.mem_coe, hunion_t]; simp
    have hb : b ∈ ((R ∪ Btilde : Finset V) : Set V) := by rw [Finset.mem_coe, hunion_t]; simp
    exact (hconn_t ⟨a, ha⟩ ⟨b, hb⟩).map ψ
  obtain ⟨ωt, hωt_bd, hωt_col, hωt_par⟩ :=
    OneTwoThree.Weighting.lemma_7 Gtilde hGtilde_conn R Btilde ⟨hdisj_t, hunion_t, hRind_t, hconn_t, hBeven_t⟩
  -- Find an odd-weighted neighbor r_e of y in Gtilde
  have hy_odd_t : Odd (wdeg Gtilde ωt y) :=
    Nat.not_even_iff_odd.mp fun hev => hy_notR ((hωt_par y).mp hev)
  have hex_re : ∃ r_e ∈ Gtilde.neighborFinset y, Odd (ωt s(y, r_e)) := by
    by_contra hnone; push Not at hnone
    have hev : Even (wdeg Gtilde ωt y) := by
      unfold wdeg
      rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
      exact Finset.sum_eq_zero fun w hw =>
        ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp (hnone w hw))
    exact (Nat.not_even_iff_odd.mpr hy_odd_t) hev
  obtain ⟨re, hre_N, hre_odd⟩ := hex_re
  have hGt_yre : Gtilde.Adj y re := (Gtilde.mem_neighborFinset y re).mp hre_N
  have hre_props : G.Adj y re ∧ re ≠ x ∧ re ≠ zy ∧ re ≠ y ∧ re ∈ R := by
    rcases hGt_yre with ⟨hG, hne1, hne2⟩ | hadd
    · have hrex : re ≠ x := fun h => hne1 (by rw [h, Sym2.eq_swap])
      have hrez : re ≠ zy := fun h => hne2 (by rw [h])
      have hrey : re ≠ y := hG.ne.symm
      have hreR : re ∈ R := by
        have hmem : re ∈ R ∪ B := by rw [hunion]; simp [hrex, hrey]
        exact (Finset.mem_union.mp hmem).resolve_right fun hB => by
          have hm : re ∈ G.neighborFinset y ∩ B := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y re).mpr hG, hB⟩
          rw [hyB_empty] at hm; exact Finset.notMem_empty re hm
      exact ⟨hG, hrex, hrez, hrey, hreR⟩
    · exfalso; rw [Sym2.eq_iff] at hadd
      rcases hadd with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hxy.ne h1.symm
      · exact hzy_y h2.symm
  obtain ⟨hG_yre, hre_x, hre_zy, hre_y, hre_R⟩ := hre_props
  -- Transfer ωt to ω₀ on G: assign μ = ωt s(x, zy) to {x, y} and {y, zy}
  let μ : ℕ := ωt s(x, zy)
  have hμ_bd : μ ∈ Finset.Icc 1 3 := hωt_bd s(x, zy) (Gtilde.mem_edgeSet.mpr (Or.inr rfl))
  let ω₀ : Sym2 V → ℕ := fun e => if e = s(x, y) ∨ e = s(y, zy) then μ else ωt e
  have hω₀_bd : IsWeighting G 3 ω₀ := by
    intro e he; dsimp only [ω₀]; split_ifs with h
    · exact hμ_bd
    · push Not at h
      induction e using Sym2.ind with | _ u v =>
      exact hωt_bd s(u, v) (Gtilde.mem_edgeSet.mpr (Or.inl ⟨G.mem_edgeSet.mp he, h.1, h.2⟩))
  -- Compare wdeg G ω₀ v with wdeg Gtilde ωt v
  have hwt_eq : ∀ v : V, v ≠ y → wdeg G ω₀ v = wdeg Gtilde ωt v := by
    intro v hvy
    by_cases hvx : v = x
    · subst hvx
      have hG_N : G.neighborFinset v = insert y ((G.neighborFinset v).erase y) :=
        (Finset.insert_erase ((G.mem_neighborFinset v y).mpr hxy)).symm
      have hGt_N : Gtilde.neighborFinset v = insert zy ((G.neighborFinset v).erase y) := by
        ext w; simp only [Gtilde.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
          G.mem_neighborFinset, Gtilde]
        constructor
        · rintro (⟨hG, h1, h2⟩ | hadd)
          · refine Or.inr ⟨fun h => h1 (by rw [h]), hG⟩
          · rw [Sym2.eq_iff] at hadd
            rcases hadd with ⟨_, rfl⟩ | ⟨h1, _⟩
            · exact Or.inl rfl
            · exact absurd h1 hxz_ne
        · rintro (rfl | ⟨hwy, hG⟩)
          · exact Or.inr rfl
          · refine Or.inl ⟨hG, fun h => ?_, fun h => ?_⟩
            · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hwy h2
              · exact hxy.ne h1
            · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxy.ne h1
              · exact hxz_ne h1
      have hzy_not : zy ∉ (G.neighborFinset v).erase y := fun hm =>
        hxz_nadj ((G.mem_neighborFinset v zy).mp (Finset.mem_of_mem_erase hm))
      unfold wdeg
      rw [hG_N, hGt_N, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_insert hzy_not]
      have h1 : ω₀ s(v, y) = ωt s(v, zy) := by simp [ω₀, μ]
      rw [h1]; congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
      have hne1 : s(v, w) ≠ s(v, y) := fun h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact hwy h
        · exact hxy.ne h
      have hne2 : s(v, w) ≠ s(y, zy) := fun h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hxy.ne h
        · exact hxz_ne h
      simp [ω₀, hne1, hne2]
    · by_cases hvz : v = zy
      · subst hvz
        have hG_N : G.neighborFinset v = insert y ((G.neighborFinset v).erase y) :=
          (Finset.insert_erase ((G.mem_neighborFinset v y).mpr hzyN.symm)).symm
        have hGt_N : Gtilde.neighborFinset v = insert x ((G.neighborFinset v).erase y) := by
          ext w; simp only [Gtilde.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
            G.mem_neighborFinset, Gtilde]
          constructor
          · rintro (⟨hG, h1, h2⟩ | hadd)
            · refine Or.inr ⟨fun h => h2 (by rw [h, Sym2.eq_swap]), hG⟩
            · rw [Sym2.eq_iff] at hadd
              rcases hadd with ⟨h1, _⟩ | ⟨_, rfl⟩
              · exact absurd h1.symm hxz_ne
              · exact Or.inl rfl
          · rintro (rfl | ⟨hwy, hG⟩)
            · exact Or.inr Sym2.eq_swap
            · refine Or.inl ⟨hG, fun h => ?_, fun h => ?_⟩
              · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hxz_ne h1.symm
                · exact hzy_y h1
              · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hzy_y h1
                · exact hwy h2
        have hx_not : x ∉ (G.neighborFinset v).erase y := fun hm =>
          hxz_nadj ((G.mem_neighborFinset v x).mp (Finset.mem_of_mem_erase hm)).symm
        unfold wdeg
        rw [hG_N, hGt_N, Finset.sum_insert (Finset.notMem_erase _ _), Finset.sum_insert hx_not]
        have h1 : ω₀ s(v, y) = ωt s(v, x) := by simp [ω₀, μ, Sym2.eq_swap]
        rw [h1]; congr 1
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwy : w ≠ y := (Finset.mem_erase.mp hw).1
        have hne1 : s(v, w) ≠ s(x, y) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hxz_ne h.symm
          · exact hzy_y h
        have hne2 : s(v, w) ≠ s(y, v) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩
          · exact hzy_y h
          · exact hwy h
        simp [ω₀, hne1, hne2]
      · have hN_eq : G.neighborFinset v = Gtilde.neighborFinset v := by
          ext w; simp only [G.mem_neighborFinset, Gtilde.mem_neighborFinset, Gtilde]
          constructor
          · intro hG
            refine Or.inl ⟨hG, fun h => ?_, fun h => ?_⟩
            · rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
              · exact hvx h
              · exact hvy h
            · rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
              · exact hvy h
              · exact hvz h
          · rintro (⟨hG, _⟩ | hadd)
            · exact hG
            · rw [Sym2.eq_iff] at hadd; rcases hadd with ⟨h, _⟩ | ⟨h, _⟩
              · exact absurd h hvx
              · exact absurd h hvz
        unfold wdeg; rw [hN_eq]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hne1 : s(v, w) ≠ s(x, y) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hvx h
          · exact hvy h
        have hne2 : s(v, w) ≠ s(y, zy) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
          · exact hvy h
          · exact hvz h
        simp [ω₀, hne1, hne2]
  have hwt_y : wdeg G ω₀ y = wdeg Gtilde ωt y + 2 * μ := by
    have hN_G : G.neighborFinset y = insert x (insert zy (Gtilde.neighborFinset y)) := by
      ext w; simp only [G.mem_neighborFinset, Gtilde.mem_neighborFinset, Finset.mem_insert, Gtilde]
      constructor
      · intro hG
        by_cases hwx : w = x
        · exact Or.inl hwx
        · by_cases hwz : w = zy
          · exact Or.inr (Or.inl hwz)
          · refine Or.inr (Or.inr (Or.inl ⟨hG, fun h => ?_, fun h => ?_⟩))
            · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hxy.ne h1.symm
              · exact hwx h2
            · rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hwz h2
              · exact hzy_y h1.symm
      · rintro (rfl | rfl | (⟨hG, _⟩ | hadd))
        · exact hxy.symm
        · exact hzyN
        · exact hG
        · rw [Sym2.eq_iff] at hadd; rcases hadd with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact absurd h1.symm hxy.ne
          · exact absurd h2.symm hzy_y
    have hx_not : x ∉ insert zy (Gtilde.neighborFinset y) := by
      simp only [Finset.mem_insert, Gtilde.mem_neighborFinset, not_or, Gtilde]
      refine ⟨hxz_ne, fun h => h.2.1 Sym2.eq_swap, fun hadd => ?_⟩
      rw [Sym2.eq_iff] at hadd; rcases hadd with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hxy.ne h1.symm
      · exact hzy_y h2.symm
    have hz_not : zy ∉ Gtilde.neighborFinset y := by
      simp only [Gtilde.mem_neighborFinset, Gtilde]
      rintro (⟨_, _, h2⟩ | hadd)
      · exact h2 rfl
      · rw [Sym2.eq_iff] at hadd; rcases hadd with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hxy.ne h1.symm
        · exact hzy_y h2.symm
    unfold wdeg
    rw [hN_G, Finset.sum_insert hx_not, Finset.sum_insert hz_not]
    have h1 : ω₀ s(y, x) = μ := by simp [ω₀, Sym2.eq_swap]
    have h2 : ω₀ s(y, zy) = μ := by simp [ω₀]
    have h3 : ∑ w ∈ Gtilde.neighborFinset y, ω₀ s(y, w) = ∑ w ∈ Gtilde.neighborFinset y, ωt s(y, w) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Gtilde.mem_neighborFinset] at hw
      rcases hw with ⟨_, h1', h2'⟩ | hadd
      · simp [ω₀, h1', h2']
      · exfalso; rw [Sym2.eq_iff] at hadd; rcases hadd with ⟨h1', _⟩ | ⟨h2', _⟩
        · exact hxy.ne h1'.symm
        · exact hzy_y h2'.symm
    rw [h1, h2, h3]; omega
  have hω₀_par : ∀ v : V, Even (wdeg G ω₀ v) ↔ v ∈ R := fun v => by
    by_cases hvy : v = y
    · subst hvy; rw [hwt_y, Nat.even_add]
      have hev2 : Even (2 * μ) := even_two_mul μ
      simp only [hev2, iff_true, hωt_par v]
    · rw [hwt_eq v hvy, hωt_par v]
  have hno_other : ∀ u v : V, G.Adj u v → u ≠ y → v ≠ y → wdeg G ω₀ u ≠ wdeg G ω₀ v := fun u v huv huy hvy => by
    have hne1 : s(u, v) ≠ s(x, y) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hvy h2
      · exact huy h1
    have hne2 : s(u, v) ≠ s(y, zy) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact huy h1
      · exact hvy h2
    rw [hwt_eq u huy, hwt_eq v hvy]
    exact hωt_col u v (Or.inl ⟨huv, hne1, hne2⟩)
  have hfinish : ∀ ω' : Sym2 V → ℕ, IsWeighting G 3 ω' →
      (∀ v : V, Even (wdeg G ω' v) ↔ v ∈ R) →
      (∀ u v : V, G.Adj u v → u ∉ R → v ∉ R → u ≠ y → v ≠ y → wdeg G ω' u ≠ wdeg G ω' v) →
      wdeg G ω' y ≠ wdeg G ω' x →
      ∃ ω'' : Sym2 V → ℕ, IsWeighting G 3 ω'' ∧ IsVertexColoring G ω'' := by
    intro ω' hbdd hpar hother hyx
    refine ⟨ω', hbdd, fun u v huv heq => ?_⟩
    by_cases huR : u ∈ R
    · by_cases hvR : v ∈ R
      · exact hRind huR hvR huv.ne huv
      · exact hvR ((hpar v).mp (heq ▸ (hpar u).mpr huR))
    · by_cases hvR : v ∈ R
      · exact huR ((hpar u).mp (heq.symm ▸ (hpar v).mpr hvR))
      · by_cases huy : u = y
        · have hvx : v = x := by
            by_contra hvx
            have hmem : v ∈ R ∪ B := by rw [hunion]; simp [hvx, huy ▸ huv.ne.symm]
            have hvB : v ∈ B := (Finset.mem_union.mp hmem).resolve_left hvR
            have hm : v ∈ G.neighborFinset y ∩ B := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y v).mpr (huy ▸ huv), hvB⟩
            rw [hyB_empty] at hm; exact Finset.notMem_empty v hm
          exact hyx (by rw [← huy, ← hvx, heq])
        · by_cases hvy : v = y
          · have hux : u = x := by
              by_contra hux
              have hmem : u ∈ R ∪ B := by rw [hunion]; simp [hux, hvy ▸ huv.ne]
              have huB : u ∈ B := (Finset.mem_union.mp hmem).resolve_left huR
              have hm : u ∈ G.neighborFinset y ∩ B := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y u).mpr (hvy ▸ huv.symm), huB⟩
              rw [hyB_empty] at hm; exact Finset.notMem_empty u hm
            exact hyx (by rw [← hvy, ← hux, heq])
          · exact hother u v huv huR hvR huy hvy heq
  by_cases hconf : wdeg G ω₀ x = wdeg G ω₀ y
  · have hne_re1 : s(y, re) ≠ s(x, y) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hxy.ne h1.symm
      · exact hre_x h2
    have hne_re2 : s(y, re) ≠ s(y, zy) := fun h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hre_zy h2
      · exact hzy_y h1.symm
    have hω₀_re : ω₀ s(y, re) = ωt s(y, re) := by simp [ω₀, hne_re1, hne_re2]
    have hω₀_re_13 : ω₀ s(y, re) = 1 ∨ ω₀ s(y, re) = 3 := by
      have hb := hω₀_bd s(y, re) (G.mem_edgeSet.mpr hG_yre); rw [Finset.mem_Icc] at hb
      have hodd : Odd (ω₀ s(y, re)) := hω₀_re ▸ hre_odd
      obtain ⟨k, hk⟩ := hodd; omega
    let c : ℕ := if ω₀ s(y, re) = 1 then 3 else 1
    have hc_13 : (ω₀ s(y, re) = 1 ∧ c = 3) ∨ (ω₀ s(y, re) = 3 ∧ c = 1) := by
      dsimp only [c]; rcases hω₀_re_13 with h1 | h3
      · simp [h1]
      · simp [h3]
    let ω : Sym2 V → ℕ := fun e => if e = s(y, re) then c else ω₀ e
    have hω_bd : IsWeighting G 3 ω := by
      intro e he; dsimp only [ω]; split_ifs
      · rw [Finset.mem_Icc]; rcases hc_13 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · exact hω₀_bd e he
    have hω_y_add : wdeg G ω y + ω₀ s(y, re) = wdeg G ω₀ y + c := by
      have hmem : re ∈ G.neighborFinset y := (G.mem_neighborFinset y re).mpr hG_yre
      unfold wdeg
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ w ∈ (G.neighborFinset y).erase re, ω s(y, w) =
          ∑ w ∈ (G.neighborFinset y).erase re, ω₀ s(y, w) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hne : s(y, w) ≠ s(y, re) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact (Finset.mem_erase.mp hw).1 h2
          · exact hre_y h1.symm
        simp [ω, hne]
      rw [hrest]; simp [ω]; omega
    have hω_re_add : wdeg G ω re + ω₀ s(y, re) = wdeg G ω₀ re + c := by
      have hmem : y ∈ G.neighborFinset re := (G.mem_neighborFinset re y).mpr hG_yre.symm
      unfold wdeg
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ w ∈ (G.neighborFinset re).erase y, ω s(re, w) =
          ∑ w ∈ (G.neighborFinset re).erase y, ω₀ s(re, w) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hne : s(re, w) ≠ s(y, re) := fun h => by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hre_y h1
          · exact (Finset.mem_erase.mp hw).1 h2
        simp [ω, hne]
      rw [hrest]; simp [ω, Sym2.eq_swap]; omega
    have hω_not_mem : ∀ v : V, v ≠ y → v ≠ re → wdeg G ω v = wdeg G ω₀ v := fun v hvy hvre => by
      unfold wdeg; refine Finset.sum_congr rfl fun w _ => ?_
      have hne : s(v, w) ≠ s(y, re) := fun h => by
        rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
        · exact hvy h
        · exact hvre h
      simp [ω, hne]
    have hω_par : ∀ v : V, Even (wdeg G ω v) ↔ v ∈ R := fun v => by
      by_cases hvy : v = y
      · subst hvy
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp fun hev => hy_notR ((hω₀_par v).mp hev)
        have hnot_ev : ¬ Even (wdeg G ω v) := by
          rw [Nat.even_iff]; rcases hc_13 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        exact ⟨fun hev => absurd hev hnot_ev, fun hR => absurd hR hy_notR⟩
      · by_cases hvre : v = re
        · subst hvre
          obtain ⟨k, hk⟩ := (hω₀_par v).mpr hre_R
          have hev : Even (wdeg G ω v) := by
            rw [Nat.even_iff]; rcases hc_13 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          exact ⟨fun _ => hre_R, fun _ => hev⟩
        · rw [hω_not_mem v hvy hvre, hω₀_par v]
    refine hfinish ω hω_bd hω_par (fun u v huv huR hvR huy hvy => ?_) ?_
    · rw [hω_not_mem u huy (fun h => huR (h ▸ hre_R)), hω_not_mem v hvy (fun h => hvR (h ▸ hre_R))]
      exact hno_other u v huv huy hvy
    · rw [hω_not_mem x hxy.ne hre_x.symm, hconf]
      rcases hc_13 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · exact hfinish ω₀ hω₀_bd hω₀_par (fun u v huv _ _ huy hvy => hno_other u v huv huy hvy) (Ne.symm hconf)

end OneTwoThreePortEvenBlue

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y)
    (hx : 3 ≤ G.degree x) (hy : 2 ≤ G.degree y)
    (R B : Finset V) (hRB : IsGoodPartition G {x, y}ᶜ R B)
    (hzx : (G.neighborFinset x ∩ B).Nonempty) :
    ∃ ω : Sym2 V → ℕ, IsWeighting G 3 ω ∧ IsVertexColoring G ω := by
  classical
  have hRB_save := hRB
  rcases hRB with ⟨hdisj, hunion, hRind, hconn, hBeven⟩
  have hx_notR : x ∉ R := fun h => by have := hunion ▸ Finset.mem_union_left B h; simp at this
  have hy_notR : y ∉ R := fun h => by have := hunion ▸ Finset.mem_union_left B h; simp at this
  have hy_insert : G.neighborFinset y ∩ R = ∅ →
      IsGoodPartition G ({x} : Finset V)ᶜ (insert y R) B ∧ (G.induce ({x}ᶜ : Set V)).Connected := by
    intro hyR_empty
    obtain ⟨w, hwN, hwx⟩ := OneTwoThreePortEvenBlue.exists_neighbor_ne (G := G) (v := y) (a := x) hy
    have hwB : w ∈ B := by
      have hmem : w ∈ R ∪ B := by rw [hunion]; simp [hwx, hwN.ne.symm]
      exact (Finset.mem_union.mp hmem).resolve_left fun hwR => by
        have hm : w ∈ G.neighborFinset y ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y w).mpr hwN, hwR⟩
        rw [hyR_empty] at hm; exact Finset.notMem_empty w hm
    exact OneTwoThreePortEvenBlue.insert_left_goodPartition G hxy.ne hRB_save hyR_empty
      ⟨w, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y w).mpr hwN, hwB⟩⟩
  by_cases hxR : (G.neighborFinset x ∩ R).Nonempty
  · by_cases hyR : (G.neighborFinset y ∩ R).Nonempty
    · exact OneTwoThreePortEvenBlue.even_blue_case_one_a G hxy hRB_save hxR hyR
    · obtain ⟨hRB', hconn_x⟩ := hy_insert (Finset.not_nonempty_iff_eq_empty.mp hyR)
      have hx_inter : G.neighborFinset x ∩ insert y R = insert y (G.neighborFinset x ∩ R) := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
        constructor
        · rintro ⟨huN, rfl | huR⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huN, huR⟩
        · rintro (rfl | ⟨huN, huR⟩)
          · exact ⟨hxy, Or.inl rfl⟩
          · exact ⟨huN, Or.inr huR⟩
      have hy_not_mem : y ∉ G.neighborFinset x ∩ R := fun h => hy_notR (Finset.mem_inter.mp h).2
      have h2 : 2 ≤ #(G.neighborFinset x ∩ insert y R) := by
        rw [hx_inter, Finset.card_insert_of_notMem hy_not_mem]
        have hpos : 0 < #(G.neighborFinset x ∩ R) := Finset.card_pos.mpr hxR
        omega
      exact OneTwoThree.Weighting.lemma_8 G x hconn_x (insert y R) B hRB' h2
        (Or.inr (Finset.card_pos.mpr hzx))
  · have hxR_empty : G.neighborFinset x ∩ R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hxR
    by_cases hyR : (G.neighborFinset y ∩ R).Nonempty
    · have hRB_swap : IsGoodPartition G ({y, x} : Finset V)ᶜ R B := by
        have hpair : ({y, x} : Finset V) = ({x, y} : Finset V) := Finset.pair_comm y x
        rwa [hpair]
      obtain ⟨hRB'', hconn_y⟩ := OneTwoThreePortEvenBlue.insert_left_goodPartition G hxy.ne.symm
        hRB_swap hxR_empty hzx
      have hy_inter : G.neighborFinset y ∩ insert x R = insert x (G.neighborFinset y ∩ R) := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, G.mem_neighborFinset]
        constructor
        · rintro ⟨huN, rfl | huR⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨huN, huR⟩
        · rintro (rfl | ⟨huN, huR⟩)
          · exact ⟨hxy.symm, Or.inl rfl⟩
          · exact ⟨huN, Or.inr huR⟩
      have hx_not_mem : x ∉ G.neighborFinset y ∩ R := fun h => hx_notR (Finset.mem_inter.mp h).2
      have h2 : 2 ≤ #(G.neighborFinset y ∩ insert x R) := by
        rw [hy_inter, Finset.card_insert_of_notMem hx_not_mem]
        have hpos : 0 < #(G.neighborFinset y ∩ R) := Finset.card_pos.mpr hyR
        omega
      by_cases hyB : (G.neighborFinset y ∩ B).Nonempty
      · exact OneTwoThree.Weighting.lemma_8 G y hconn_y (insert x R) B hRB'' h2
          (Or.inr (Finset.card_pos.mpr hyB))
      · have hyB_empty : G.neighborFinset y ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hyB
        by_cases hy_even : Even (G.degree y)
        · have hy_eq : G.neighborFinset y ∩ insert x R = G.neighborFinset y := by
            ext u; simp only [Finset.mem_inter, Finset.mem_insert, and_iff_left_iff_imp, G.mem_neighborFinset]
            intro huN; by_cases hux : u = x
            · exact Or.inl hux
            · have hmem : u ∈ R ∪ B := by rw [hunion]; simp [hux, huN.ne.symm]
              exact Or.inr ((Finset.mem_union.mp hmem).resolve_right fun huB => by
                have hm : u ∈ G.neighborFinset y ∩ B := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y u).mpr huN, huB⟩
                rw [hyB_empty] at hm; exact Finset.notMem_empty u hm)
          exact OneTwoThree.Weighting.lemma_8 G y hconn_y (insert x R) B hRB'' h2
            (Or.inl (by rw [hy_eq, G.card_neighborFinset_eq_degree]; exact hy_even))
        · exact OneTwoThreePortEvenBlue.even_blue_case_two_d G hxy hy hRB_save hxR_empty hyB_empty
            (Nat.not_even_iff_odd.mp hy_even)
    · -- Both N(x) ∩ R = ∅ and N(y) ∩ R = ∅ -> Lemma 9 at x with u₀ = y!
      obtain ⟨hRB', hconn_x⟩ := hy_insert (Finset.not_nonempty_iff_eq_empty.mp hyR)
      obtain ⟨zx, hzx_mem⟩ := hzx
      rw [Finset.mem_inter, G.mem_neighborFinset] at hzx_mem
      obtain ⟨zx', hzx'N, hzx'_y, hzx'_zx⟩ :=
        OneTwoThreePortEvenBlue.exists_neighbor_ne_pair (G := G) (v := x) (a := y) (b := zx) hx
      have hzx'B : zx' ∈ B := by
        have hmem : zx' ∈ R ∪ B := by rw [hunion]; simp [hzx'N.ne.symm, hzx'_y]
        exact (Finset.mem_union.mp hmem).resolve_left fun hR => by
          have hm : zx' ∈ G.neighborFinset x ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x zx').mpr hzx'N, hR⟩
          rw [hxR_empty] at hm; exact Finset.notMem_empty zx' hm
      have hzx0 : zx ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_right R hzx_mem.2)
      have hzx'0 : zx' ∈ ((R ∪ B : Finset V) : Set V) := Finset.mem_coe.mpr (Finset.mem_union_right R hzx'B)
      obtain ⟨q₀⟩ := hconn ⟨zx, hzx0⟩ ⟨zx', hzx'0⟩
      let q := q₀.bypass
      have hq_path : q.IsPath := q₀.bypass_isPath
      let φ : (G.between (R : Set V) (B : Set V)).induce ((R ∪ B : Finset V) : Set V) →g
          G.between ((insert y R : Finset V) : Set V) (B : Set V) :=
        { toFun := Subtype.val
          map_rel' := fun {u v} huv => by
            refine ⟨huv.1, ?_⟩
            rcases huv.2 with ⟨huR, hvB⟩ | ⟨huB, hvR⟩
            · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp huR)), hvB⟩
            · exact Or.inr ⟨huB, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hvR))⟩ }
      let p : (G.between ((insert y R : Finset V) : Set V) (B : Set V)).Walk zx zx' := q.map φ
      have hsupp : p.support = q.support.map Subtype.val := SimpleGraph.Walk.support_map φ q
      have hp_path : p.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, hsupp]; exact hq_path.support_nodup.map Subtype.val_injective
      have hp_pos : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp
        (SimpleGraph.Walk.not_nil_of_ne (Ne.symm hzx'_zx))
      have hy_not_p : y ∉ p.support := fun hm => by
        rw [hsupp, List.mem_map] at hm
        obtain ⟨u, _, hu⟩ := hm
        have h : u.1 ∈ ({x, y} : Finset V)ᶜ := by rw [← hunion]; exact Finset.mem_coe.mp u.2
        simp [hu] at h
      have hN_x : G.neighborFinset x ∩ insert y R = {y} := by
        ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, G.mem_neighborFinset]
        constructor
        · rintro ⟨huN, rfl | huR⟩
          · rfl
          · exfalso; have hm : u ∈ G.neighborFinset x ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr huN, huR⟩
            rw [hxR_empty] at hm; exact Finset.notMem_empty u hm
        · rintro rfl; exact ⟨hxy, Or.inl rfl⟩
      exact OneTwoThree.Weighting.lemma_9 G x hconn_x (insert y R) B hRB' y (Finset.mem_insert_self y R) hN_x
        ⟨zx, zx', Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x zx).mpr hzx_mem.1, hzx_mem.2⟩,
         Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x zx').mpr hzx'N, hzx'B⟩,
         p, hp_path, hp_pos, hy_not_p⟩
