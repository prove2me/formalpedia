-- Prove2me | solution 1 for AirrOpenTuzaFrontier.tuza_haxell_66_23
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-18T01:09:14.362411+00:00
-- url     : https://prove2.me/submissions/5fd5fce3-0417-4ac5-9d19-2d4255729dcb

import Definitions.hex_e5.hex_3c.Def_AirrOpenTuzaFrontier
import Definitions.hex_96.hex_3d.Def_TuzaBelowEightThirds_TuzaMain
import Theorems.hex_60.hex_7d.Thm_TuzaBelowEightThirds_TuzaEndToEnd_erdos_167_upstream_bootstrapped

namespace TuzaAirrBridgeLocal

open AirrOpenTuzaFrontier

def toMathlibGraph {n : Nat} (G : AirrOpenTuzaFrontier.SimpleGraph n) :
    _root_.SimpleGraph (Fin n) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h => by rw [G.symm]; exact h⟩
  loopless := ⟨fun u h => by rw [G.loopless] at h; cases h⟩

lemma edge_ext {n : Nat} {e1 e2 : AirrOpenTuzaFrontier.Edge n}
    (hu : e1.u = e2.u) (hv : e1.v = e2.v) : e1 = e2 := by
  cases e1; cases e2; cases hu; cases hv; rfl

def finsetToTriangle {n : Nat} (T : Finset (Fin n)) (hcard : T.card = 3) :
    AirrOpenTuzaFrontier.Triangle n :=
  let hne0 : T.Nonempty := Finset.card_pos.mp (by omega)
  let a := T.min' hne0
  let T1 := T.erase a
  have hcard1 : T1.card = 2 := by
    have ha : a ∈ T := Finset.min'_mem T hne0
    have h1 : (T.erase a).card = T.card - 1 := Finset.card_erase_of_mem ha
    dsimp only [T1]; omega
  let hne1 : T1.Nonempty := Finset.card_pos.mp (by omega)
  let b := T1.min' hne1
  let T2 := T1.erase b
  have hcard2 : T2.card = 1 := by
    have hb : b ∈ T1 := Finset.min'_mem T1 hne1
    have h2 : (T1.erase b).card = T1.card - 1 := Finset.card_erase_of_mem hb
    dsimp only [T2]; omega
  let hne2 : T2.Nonempty := Finset.card_pos.mp (by omega)
  let c := T2.min' hne2
  have hab : a.val < b.val := by
    have hb1 : b ∈ T1 := Finset.min'_mem T1 hne1
    have hbT : b ∈ T := Finset.mem_of_mem_erase hb1
    have hba : b ≠ a := Finset.ne_of_mem_erase hb1
    have hle : a ≤ b := Finset.min'_le T b hbT
    exact lt_of_le_of_ne hle (Fin.val_ne_of_ne (Ne.symm hba))
  have hbc : b.val < c.val := by
    have hc2 : c ∈ T2 := Finset.min'_mem T2 hne2
    have hc1 : c ∈ T1 := Finset.mem_of_mem_erase hc2
    have hcb : c ≠ b := Finset.ne_of_mem_erase hc2
    have hle : b ≤ c := Finset.min'_le T1 c hc1
    exact lt_of_le_of_ne hle (Fin.val_ne_of_ne (Ne.symm hcb))
  ⟨a, b, c, hab, hbc⟩

lemma finsetToTriangle_mem {n : Nat} (T : Finset (Fin n)) (hcard : T.card = 3) :
    (finsetToTriangle T hcard).a ∈ T ∧
    (finsetToTriangle T hcard).b ∈ T ∧
    (finsetToTriangle T hcard).c ∈ T := by
  dsimp only [finsetToTriangle]
  have hne0 : T.Nonempty := Finset.card_pos.mp (by omega)
  have ha : T.min' hne0 ∈ T := Finset.min'_mem T hne0
  have hcard1 : (T.erase (T.min' hne0)).card = 2 := by
    have := Finset.card_erase_of_mem ha; omega
  have hne1 : (T.erase (T.min' hne0)).Nonempty := Finset.card_pos.mp (by omega)
  have hb1 : (T.erase (T.min' hne0)).min' hne1 ∈ T.erase (T.min' hne0) :=
    Finset.min'_mem _ hne1
  have hb : (T.erase (T.min' hne0)).min' hne1 ∈ T := Finset.mem_of_mem_erase hb1
  have hcard2 : ((T.erase (T.min' hne0)).erase ((T.erase (T.min' hne0)).min' hne1)).card = 1 := by
    have := Finset.card_erase_of_mem hb1; omega
  have hne2 : ((T.erase (T.min' hne0)).erase ((T.erase (T.min' hne0)).min' hne1)).Nonempty :=
    Finset.card_pos.mp (by omega)
  have hc2 := Finset.min'_mem _ hne2
  have hc1 := Finset.mem_of_mem_erase hc2
  have hc := Finset.mem_of_mem_erase hc1
  exact ⟨ha, hb, hc⟩

lemma mem_triEdges_vertices_mem {n : Nat} {T : Finset (Fin n)} (hcard : T.card = 3)
    {e : AirrOpenTuzaFrontier.Edge n}
    (he : e ∈ AirrOpenTuzaFrontier.triEdges (finsetToTriangle T hcard)) :
    e.u ∈ T ∧ e.v ∈ T := by
  obtain ⟨ha, hb, hc⟩ := finsetToTriangle_mem T hcard
  simp only [AirrOpenTuzaFrontier.triEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨ha, hb⟩
  · exact ⟨hb, hc⟩
  · exact ⟨ha, hc⟩

lemma finsetToTriangle_isTriangle {n : Nat}
    (G : AirrOpenTuzaFrontier.SimpleGraph n)
    (T : Finset (Fin n)) (hT : (toMathlibGraph G).IsNClique 3 T) :
    AirrOpenTuzaFrontier.isTriangle G (finsetToTriangle T hT.card_eq) := by
  set t := finsetToTriangle T hT.card_eq
  obtain ⟨ha, hb, hc⟩ := finsetToTriangle_mem T hT.card_eq
  have hab : t.a ≠ t.b := Fin.ne_of_lt t.hab
  have hbc : t.b ≠ t.c := Fin.ne_of_lt t.hbc
  have hac : t.a ≠ t.c := Fin.ne_of_lt (Nat.lt_trans t.hab t.hbc)
  exact ⟨hT.isClique ha hb hab, hT.isClique hb hc hbc, hT.isClique ha hc hac⟩

lemma finsetToTriangle_edgeDisjoint {n : Nat}
    {S T : Finset (Fin n)} (hS : S.card = 3) (hT : T.card = 3)
    (hinter : (S ∩ T).card ≤ 1) :
    AirrOpenTuzaFrontier.edgeDisjoint (finsetToTriangle S hS) (finsetToTriangle T hT) := by
  intro e heS heT
  obtain ⟨huS, hvS⟩ := mem_triEdges_vertices_mem hS heS
  obtain ⟨huT, hvT⟩ := mem_triEdges_vertices_mem hT heT
  have huv : e.u ≠ e.v := Fin.ne_of_lt e.hlt
  have hgt : 1 < (S ∩ T).card :=
    Finset.one_lt_card.mpr
      ⟨e.u, Finset.mem_inter.mpr ⟨huS, huT⟩, e.v, Finset.mem_inter.mpr ⟨hvS, hvT⟩, huv⟩
  omega

lemma sym2_exists_mk {α : Type*} (e : Sym2 α) : ∃ u v : α, s(u, v) = e :=
  Sym2.ind (fun u v => ⟨u, v, rfl⟩) e

noncomputable def sym2ToEdge {n : Nat} (e : Sym2 (Fin n)) (hnd : ¬ e.IsDiag) :
    AirrOpenTuzaFrontier.Edge n :=
  let u := Classical.choose (sym2_exists_mk e)
  let v := Classical.choose (Classical.choose_spec (sym2_exists_mk e))
  have heq : s(u, v) = e := Classical.choose_spec (Classical.choose_spec (sym2_exists_mk e))
  have huv : u ≠ v := by
    intro h
    apply hnd
    rw [← heq, h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  if hlt : u.val < v.val then ⟨u, v, hlt⟩
  else ⟨v, u, lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => huv (Fin.ext h.symm))⟩

lemma sym2ToEdge_mk {n : Nat} (e : Sym2 (Fin n)) (hnd : ¬ e.IsDiag) :
    s((sym2ToEdge e hnd).u, (sym2ToEdge e hnd).v) = e := by
  dsimp only [sym2ToEdge]
  set u := Classical.choose (sym2_exists_mk e)
  set v := Classical.choose (Classical.choose_spec (sym2_exists_mk e))
  have heq : s(u, v) = e := Classical.choose_spec (Classical.choose_spec (sym2_exists_mk e))
  split_ifs
  · exact heq
  · rw [Sym2.eq_swap]; exact heq

lemma sym2ToEdge_eq_of_mk {n : Nat} {e : Sym2 (Fin n)} {hnd : ¬ e.IsDiag}
    {f : AirrOpenTuzaFrontier.Edge n} (heq : s(f.u, f.v) = e) :
    sym2ToEdge e hnd = f := by
  have hmk : s((sym2ToEdge e hnd).u, (sym2ToEdge e hnd).v) = s(f.u, f.v) := by
    rw [sym2ToEdge_mk, heq]
  have hcases := Sym2.eq_iff.mp hmk
  rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact edge_ext hu hv
  · exfalso
    have h1 := (sym2ToEdge e hnd).hlt
    have h2 := f.hlt
    rw [hu, hv] at h1
    omega

theorem bootstrapped_airr_cover :
    ∀ (n nu : Nat) (G : AirrOpenTuzaFrontier.SimpleGraph n),
      (∀ P : List (AirrOpenTuzaFrontier.Triangle n), isPacking G P → P.length ≤ nu) →
      ∃ C : List (AirrOpenTuzaFrontier.Edge n),
        isCover G C ∧ 1149087 * C.length ≤ 3062375 * nu := by
  classical
  intro n nu G hpack
  have hpack_up :
      ∀ P : Finset (Finset (Fin n)),
        TuzaBelowEightThirds.TuzaEndToEnd.UpstreamTrianglePacking (toMathlibGraph G) P → P.card ≤ nu := by
    intro P ⟨hcliq, hpw⟩
    let L : List (AirrOpenTuzaFrontier.Triangle n) :=
      P.toList.attach.map (fun ⟨T, hT⟩ =>
        finsetToTriangle T (hcliq T (Finset.mem_toList.mp hT)).card_eq)
    have hL_pack : isPacking G L := by
      constructor
      · intro t ht
        rcases List.mem_map.mp ht with ⟨⟨T, hT⟩, _, rfl⟩
        exact finsetToTriangle_isTriangle G T (hcliq T (Finset.mem_toList.mp hT))
      · dsimp only [L]
        rw [List.pairwise_map]
        have hnodup : P.toList.Pairwise (· ≠ ·) := P.nodup_toList
        have hattach_pw : P.toList.attach.Pairwise (fun x y => x.1 ≠ y.1) :=
          List.pairwise_iff_getElem.mpr (fun i j hi hj hij => by
            have hget := List.pairwise_iff_getElem.mp hnodup i j
              (by simpa using hi) (by simpa using hj) hij
            simpa using hget)
        exact hattach_pw.imp (fun {x y} hne =>
          finsetToTriangle_edgeDisjoint
            (hcliq x.1 (Finset.mem_toList.mp x.2)).card_eq
            (hcliq y.1 (Finset.mem_toList.mp y.2)).card_eq
            (hpw (Finset.mem_toList.mp x.2) (Finset.mem_toList.mp y.2) hne))
    have hlen : L.length = P.card := by simp [L, Finset.length_toList]
    have hle := hpack L hL_pack
    omega
  obtain ⟨E, hE_sub, hE_card, hcf⟩ :=
    TuzaBelowEightThirds.TuzaEndToEnd.erdos_167_upstream_bootstrapped (toMathlibGraph G) nu hpack_up
  let C : List (AirrOpenTuzaFrontier.Edge n) :=
    E.toList.attach.map (fun ⟨e, he⟩ =>
      sym2ToEdge e ((toMathlibGraph G).not_isDiag_of_mem_edgeSet (hE_sub (Finset.mem_toList.mp he))))
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro f hf
    rcases List.mem_map.mp hf with ⟨⟨e, he⟩, _, rfl⟩
    have heG : e ∈ (toMathlibGraph G).edgeSet := hE_sub (Finset.mem_toList.mp he)
    have hnd : ¬ e.IsDiag := (toMathlibGraph G).not_isDiag_of_mem_edgeSet heG
    have hmk : s((sym2ToEdge e hnd).u, (sym2ToEdge e hnd).v) = e := sym2ToEdge_mk e hnd
    rw [← hmk] at heG
    exact heG
  · intro t ht
    by_contra hmiss
    have hmiss' : ∀ f ∈ AirrOpenTuzaFrontier.triEdges t, f ∉ C :=
      fun f hf hfC => hmiss ⟨f, hf, hfC⟩
    let T : Finset (Fin n) := {t.a, t.b, t.c}
    have hab : t.a ≠ t.b := Fin.ne_of_lt t.hab
    have hbc : t.b ≠ t.c := Fin.ne_of_lt t.hbc
    have hac : t.a ≠ t.c := Fin.ne_of_lt (Nat.lt_trans t.hab t.hbc)
    have hcardT : T.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    have hmem_not_E : ∀ (f : AirrOpenTuzaFrontier.Edge n),
        f ∈ AirrOpenTuzaFrontier.triEdges t → s(f.u, f.v) ∉ E := by
      intro f hf hmemE
      have hfC : f ∈ C := by
        dsimp only [C]
        refine List.mem_map.mpr ⟨⟨s(f.u, f.v), Finset.mem_toList.mpr hmemE⟩,
          List.mem_attach _ _, ?_⟩
        exact sym2ToEdge_eq_of_mk rfl
      exact hmiss' f hf hfC
    have hE_ab : s(t.a, t.b) ∉ E :=
      hmem_not_E ⟨t.a, t.b, t.hab⟩ (by simp [AirrOpenTuzaFrontier.triEdges])
    have hE_bc : s(t.b, t.c) ∉ E :=
      hmem_not_E ⟨t.b, t.c, t.hbc⟩ (by simp [AirrOpenTuzaFrontier.triEdges])
    have hE_ac : s(t.a, t.c) ∉ E :=
      hmem_not_E ⟨t.a, t.c, Nat.lt_trans t.hab t.hbc⟩ (by simp [AirrOpenTuzaFrontier.triEdges])
    have hcliqT : ((toMathlibGraph G).deleteEdges (E : Set (Sym2 (Fin n)))).IsNClique 3 T := by
      refine ⟨?_, hcardT⟩
      intro x hx y hy hxy
      simp only [_root_.SimpleGraph.deleteEdges_adj, Finset.mem_coe]
      have hx' : x = t.a ∨ x = t.b ∨ x = t.c := by simpa [T] using hx
      have hy' : y = t.a ∨ y = t.b ∨ y = t.c := by simpa [T] using hy
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨ht.1, hE_ab⟩
      · exact ⟨ht.2.2, hE_ac⟩
      · exact ⟨by simpa [toMathlibGraph, G.symm] using ht.1, by rwa [Sym2.eq_swap]⟩
      · exact (hxy rfl).elim
      · exact ⟨ht.2.1, hE_bc⟩
      · exact ⟨by simpa [toMathlibGraph, G.symm] using ht.2.2, by rwa [Sym2.eq_swap]⟩
      · exact ⟨by simpa [toMathlibGraph, G.symm] using ht.2.1, by rwa [Sym2.eq_swap]⟩
      · exact (hxy rfl).elim
    exact hcf T hcliqT
  · have hlen : C.length = E.card := by simp [C, Finset.length_toList]
    omega

end TuzaAirrBridgeLocal

open AirrOpenTuzaFrontier

theorem solution :
    ∀ (n nu : Nat) (G : SimpleGraph n),
      (∀ P : List (Triangle n), isPacking G P → P.length ≤ nu) →
      ∃ C : List (Edge n), isCover G C ∧ 23 * C.length ≤ 66 * nu := by
  intro n nu G hpack
  obtain ⟨C, hcov, hbd⟩ := TuzaAirrBridgeLocal.bootstrapped_airr_cover n nu G hpack
  exact ⟨C, hcov, by omega⟩
