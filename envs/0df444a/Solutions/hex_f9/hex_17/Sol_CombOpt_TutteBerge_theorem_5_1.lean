-- Prove2me | solution 1 for CombOpt.TutteBerge.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:25:26.352599+00:00
-- url     : https://prove2.me/submissions/11b8c2f1-3221-470d-b04a-6f8768fb01c0

import Mathlib
import Definitions.hex_f8.hex_26.Def_CombOpt_TutteBerge_Multigraph
import Definitions.hex_57.hex_fa.Def_CombOpt_TutteBerge_Multigraph_IsMatching
import Definitions.hex_b5.hex_71.Def_CombOpt_TutteBerge_Multigraph_IsMaximumMatching
import Definitions.hex_7b.hex_6f.Def_CombOpt_TutteBerge_Multigraph_Path
import Definitions.hex_79.hex_b9.Def_CombOpt_TutteBerge_Multigraph_Path_IsAugmenting
import Theorems.hex_40.hex_91.Thm_PathsTreesFlowers_Duality_berge_3_7
open CombOpt.TutteBerge
open scoped Sym2
namespace BergeTransfer
private def Alt {E : Type*} (M : Set E) (e f : E) : Prop := (e ∈ M ↔ f ∉ M)
private def Listed {V E : Type*} (G : Multigraph V E) (M : Set E) (vs : List V) (es : List E) : Prop :=
  vs.Nodup ∧ vs.length = es.length + 1 ∧ es.map G.ends = vs.zipWith (fun a b => s(a,b)) vs.tail ∧ es.IsChain (Alt M) ∧ es ≠ [] ∧ (∀ a ∈ vs.head?, a ∈ G.exposedNodes M) ∧ ∀ b ∈ vs.getLast?, b ∈ G.exposedNodes M
private lemma endpoints {V E : Type*} {G : Multigraph V E} {v w : V} (P : G.Path v w) : P.nodes.head? = some v ∧ P.nodes.getLast? = some w ∧ P.nodes.length = P.edges.length+1 ∧ P.edges.map G.ends = P.nodes.zipWith (fun a b => s(a,b)) P.nodes.tail := by
  induction P with
  | nil => simp [Multigraph.Path.nodes,Multigraph.Path.edges]
  | @cons u v w e h P ih =>
    obtain ⟨head,last,len,pairs⟩ := ih
    obtain ⟨vs,hvs⟩ := List.head?_eq_some_iff.mp head
    simp [Multigraph.Path.nodes,Multigraph.Path.edges,hvs,h,pairs,hvs ▸ last,hvs ▸ len] at *
    all_goals first | assumption | omega
private lemma fromLists {V E : Type*} (G : Multigraph V E) (es : List E) (u : V) (more : List V) (len : more.length = es.length) (pairs : es.map G.ends = (u::more).zipWith (fun a b => s(a,b)) more) : ∃ (w : V) (P : G.Path u w), P.nodes = u::more ∧ P.edges = es := by
  induction es generalizing u more with
  | nil =>
    have hx : more = [] := by simpa using len
    subst more; exact ⟨u,.nil u,rfl,rfl⟩
  | cons e es ih =>
    cases more with
    | nil => simp at len
    | cons v vs =>
      obtain ⟨he,hs⟩ := List.cons.inj pairs
      obtain ⟨w,P,nodes,edges⟩ := ih v vs (by simpa using len) hs
      exact ⟨w,.cons e he P,by simp [Multigraph.Path.nodes,nodes],by simp [Multigraph.Path.edges,edges]⟩
private lemma listed_iff {V E : Type*} (G : Multigraph V E) (M : Set E) : (∃ vs es, Listed G M vs es) ↔ ∃ (u w : V) (P : G.Path u w), P.IsAugmenting M := by
  classical
  constructor
  · rintro ⟨vs,es,nd,len,pairs,alt,ne,first,last⟩
    cases vs with
    | nil => simp at len
    | cons u vs =>
      obtain ⟨w,P,nodes,edges⟩ := fromLists G es u vs (by simpa using len) pairs
      have ep := endpoints P
      have hlast : (u::vs).getLast? = some w := nodes ▸ ep.2.1
      have vsne : vs ≠ [] := by rintro rfl; exact ne (by simpa using len.symm)
      have hwend : w ∈ vs := by rw [List.getLast?_cons_of_ne_nil vsne] at hlast; exact List.mem_of_getLast? hlast
      refine ⟨u,w,P,by simpa only [Multigraph.Path.IsSimple,nodes] using nd,?_,fun h => (List.nodup_cons.mp nd).1 (h ▸ hwend),first u (by simp),last w (by simp [hlast])⟩
      unfold Multigraph.Path.IsAlternating; rw [edges]; apply alt.imp; intro e f h; unfold Alt at h; tauto
  · rintro ⟨u,w,P,nd,alt,ne,first,last⟩
    obtain ⟨head,ep,len,pairs⟩ := endpoints P
    refine ⟨P.nodes,P.edges,nd,len,pairs,?_,?_,by simpa [head] using first,by simpa [ep] using last⟩
    · apply alt.imp; intro e f h; unfold Alt; tauto
    · intro h; cases P with | nil => exact ne rfl | cons e he p => simp [Multigraph.Path.edges] at h

private lemma map_listed {V E U F : Type*} {G : Multigraph V E} {H : Multigraph U F} {M : Set E} {N : Set F} {vs : List V} {es : List E} (h : Listed G M vs es) (v : V → U) (f : E → F) (inj : Function.Injective v) (inc : ∀ e ∈ es, H.ends (f e) = (G.ends e).map v) (mem : ∀ e ∈ es, f e ∈ N ↔ e ∈ M) (exp : ∀ a ∈ G.exposedNodes M, v a ∈ H.exposedNodes N) : Listed H N (vs.map v) (es.map f) := by
  classical
  obtain ⟨nd,len,pairs,chain,ne,first,last⟩ := h
  refine ⟨nd.map inj,by simpa using len,?_,?_,by simpa using ne,?_,?_⟩
  · simp only [List.map_map,Function.comp_def]; rw [List.map_congr_left inc]
    have eq := congrArg (List.map (Sym2.map v)) pairs
    have tail : (vs.map v).tail = vs.tail.map v := by cases vs <;> rfl
    rw [tail,List.zipWith_map]
    simpa only [List.map_map,List.map_zipWith,Function.comp_def,Sym2.map_mk] using eq
  · rw [List.isChain_map]; apply chain.imp_of_mem_imp; intro a b ha hb; unfold Alt; rw [mem a ha,mem b hb]; exact id
  · intro a; rw [List.head?_map]; rintro h; obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h; exact exp b (first b hb)
  · intro a; rw [List.getLast?_map]; rintro h; obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h; exact exp b (last b hb)
private lemma nonloop_path {V E : Type*} {G : Multigraph V E} {u w : V} (P : G.Path u w) (h : P.nodes.Nodup) : ∀ e ∈ P.edges, ¬ (G.ends e).IsDiag := by
  induction P with
  | nil => simp [Multigraph.Path.edges]
  | @cons u v w e he P ih =>
    change (u :: P.nodes).Nodup at h
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    intro j hj; rcases List.mem_cons.mp hj with rfl | tail
    · rw [he,Sym2.mk_isDiag_iff]; rintro rfl; exact ne (List.mem_of_mem_head? (endpoints P).1)
    · exact ih nd j tail

end BergeTransfer
open BergeTransfer
open CombOpt.TutteBerge
open scoped Sym2

theorem solution {V E : Type*} [Finite V] [Finite E] (G : CombOpt.TutteBerge.Multigraph V E) (M : Set E) (hM : G.IsMatching M) : G.IsMaximumMatching M ↔ ¬ ∃ (u w : V) (P : G.Path u w), P.IsAugmenting M := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite {e : E // ¬ (G.ends e).IsDiag}
  let V₀ := Fin (Fintype.card V)
  let E₀ := Fin (Fintype.card {e : E // ¬ (G.ends e).IsDiag})
  let v : V ≃ V₀ := Fintype.equivFin V
  let k : {e : E // ¬ (G.ends e).IsDiag} ≃ E₀ := Fintype.equivFin _
  let f (e : E₀) : E := (k.symm e).val
  have inj : Function.Injective f := Subtype.val_injective.comp k.symm.injective
  let H : EdmondsMatching65.Polyhedron.Graph V₀ E₀ := ⟨fun i => (G.ends (f i)).map v,fun i => fun h => (k.symm i).property ((Sym2.isDiag_map v.injective).mp h)⟩
  have incident (a : V) (i : E₀) : v a ∈ H.ends i ↔ a ∈ G.ends (f i) := by simp [H,Sym2.mem_map]
  let back (N : Set E) := Finset.univ.filter fun i : E₀ => f i ∈ N
  let forward (I : Finset E₀) := f '' (I : Set E₀)
  have one (I : Finset E₀) (i : E₀) : f i ∈ forward I ↔ i ∈ I := by simp [forward,inj.eq_iff]
  have two (N : Set E) (i) : i ∈ back N ↔ f i ∈ N := by simp [back]
  have surj (N : Set E) (hn : G.IsMatching N) : forward (back N) = N := by
    ext e; constructor
    · rintro ⟨i,hi,rfl⟩; exact (two N i).mp hi
    · intro he
      let i := k ⟨e,hn.1 e he⟩
      have eq : f i = e := by simp [f,i]
      exact ⟨i,(two N i).mpr (eq ▸ he),eq⟩
  have equiv (I : Finset E₀) : EdmondsMatching65.Polyhedron.IsMatching H I ↔ G.IsMatching (forward I) := by
    constructor
    · intro hm; refine ⟨?_,?_⟩
      · rintro _ ⟨i,_,rfl⟩; exact (k.symm i).property
      · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ a hai haj; by_contra ne; exact hm i hi j hj (fun eq => ne (congrArg f eq)) (v a) ((incident a i).mpr hai) ((incident a j).mpr haj)
    · rintro hm i hi j hj ne a hai haj; obtain ⟨a,rfl⟩ := v.surjective a
      exact ne (inj (hm.2 _ ((one I i).mpr hi) _ ((one I j).mpr hj) a ((incident a i).mp hai) ((incident a j).mp haj)))
  have size (I : Finset E₀) : (forward I).ncard = I.card := by simp [forward,Set.ncard_image_of_injective _ inj]
  let I := back M
  have fi : forward I = M := surj M hM
  have matchI := (equiv I).mpr (fi.symm ▸ hM)
  have max_iff : G.IsMaximumMatching M ↔ PathsTreesFlowers.Duality.IsMaxMatching H I := by
    constructor
    · intro best; refine ⟨matchI,fun J hj => ?_⟩; rw [← size,← size,fi]; exact best.2 _ ((equiv J).mp hj)
    · intro best; refine ⟨hM,fun N hn => ?_⟩; rw [← fi,← surj N hn,size,size]; exact best.2 _ ((equiv _).mpr ((surj N hn).symm ▸ hn))
  rw [max_iff]; have berge := PathsTreesFlowers.Duality.berge_3_7 H I matchI
  have exposed (a : V) : a ∈ G.exposedNodes M ↔ PathsTreesFlowers.Duality.IsExposed H I (v a) := by
    constructor
    · rintro hx i hi ha; exact hx ⟨f i,(two M i).mp hi,(incident a i).mp ha⟩
    · rintro hx ⟨e,he,ha⟩; rw [← fi] at he; obtain ⟨i,hi,rfl⟩ := he; exact hx i hi ((incident a i).mpr ha)
  let H' : CombOpt.TutteBerge.Multigraph V₀ E₀ := ⟨H.ends⟩
  have exH (a : V₀) : a ∈ H'.exposedNodes (I : Set E₀) ↔ PathsTreesFlowers.Duality.IsExposed H I a := by
    constructor
    · rintro hx i hi ha; exact hx ⟨i,hi,ha⟩
    · rintro hx ⟨i,hi,ha⟩; exact hx i hi ha
  have lists : (∃ vs es, BergeTransfer.Listed H' (I : Set E₀) vs es) ↔ ¬ PathsTreesFlowers.Duality.IsMaxMatching H I := by
    rw [berge]; constructor
    · rintro ⟨vs,es,nd,len,pairs,alt,ne,start,finish⟩; exact ⟨vs,es,⟨⟨nd,len,pairs⟩,alt⟩,ne,fun a ha => (exH a).mp (start a ha),fun a ha => (exH a).mp (finish a ha)⟩
    · rintro ⟨vs,es,⟨⟨nd,len,pairs⟩,alt⟩,ne,start,finish⟩; exact ⟨vs,es,nd,len,pairs,alt,ne,fun a ha => (exH a).mpr (start a ha),fun a ha => (exH a).mpr (finish a ha)⟩
  constructor
  · rintro best ⟨u,w,P,hp⟩
    have pe : P.edges ≠ [] := by cases P with | nil => exact (hp.2.2.1 rfl).elim | cons e h p => simp [Multigraph.Path.edges]
    have good := BergeTransfer.nonloop_path P hp.1
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ pe
    let defaultI := k ⟨e,good e he⟩
    let code (j : E) := if h : ¬ (G.ends j).IsDiag then k ⟨j,h⟩ else defaultI
    have inv (j) (hj : j ∈ P.edges) : f (code j) = j := by simp [f,code,good j hj]
    obtain ⟨head,last,len,pairs⟩ := BergeTransfer.endpoints P
    have listed : BergeTransfer.Listed G M P.nodes P.edges := ⟨hp.1,len,pairs,hp.2.1.imp (fun a b h => by unfold BergeTransfer.Alt; tauto),pe,by simpa [head] using hp.2.2.2.1,by simpa [last] using hp.2.2.2.2⟩
    apply (lists.mp ?_) best
    exact ⟨_,_,BergeTransfer.map_listed (H := H') listed v code v.injective (fun j hj => by change (G.ends (f (code j))).map v = _; rw [inv j hj]) (fun j hj => (two M _).trans (by rw [inv j hj])) (fun a ha => (exH _).mpr ((exposed a).mp ha))⟩
  · intro no; by_contra small; obtain ⟨vs,es,listed⟩ := lists.mpr small
    apply no; apply (BergeTransfer.listed_iff G M).mp
    refine ⟨_,_,BergeTransfer.map_listed listed v.symm f v.symm.injective (fun j _ => ?_) (fun j _ => (two M j).symm) (fun a ha => (exposed _).mpr (by simpa using (exH a).mp ha))⟩
    change G.ends (f j) = ((G.ends (f j)).map v).map v.symm; simp [Sym2.map_map]
