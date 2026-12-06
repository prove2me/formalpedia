-- Prove2me | solution 1 for CombOpt.TutteBerge.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:50:36.423129+00:00
-- url     : https://prove2.me/submissions/1a08eb6b-c020-4ef4-89eb-0754ca87e65f

import Mathlib
import Definitions.hex_f8.hex_26.Def_CombOpt_TutteBerge_Multigraph
import Definitions.hex_b4.hex_13.Def_CombOpt_TutteBerge_Multigraph_IsInessential
import Definitions.hex_7b.hex_6f.Def_CombOpt_TutteBerge_Multigraph_Path
import Definitions.hex_67.hex_a0.Def_CombOpt_TutteBerge_Multigraph_Path_edgeSet
import Definitions.hex_65.hex_ed.Def_CombOpt_TutteBerge_Multigraph_Path_nodeSet
import Definitions.hex_ba.hex_6a.Def_CombOpt_TutteBerge_Multigraph_Path_IsTight
import Definitions.hex_2a.hex_3e.Def_CombOpt_TutteBerge_Multigraph_shrink
import Theorems.hex_b6.hex_9f.Thm_CombOpt_TutteBerge_eq_5_2
open CombOpt.TutteBerge
open scoped Sym2
namespace TightBlossom
variable {V E : Type*} [Finite V] [Finite E] (G : Multigraph V E)
private lemma restrict_match {M X : Set E} (hm : G.IsMatching M) (sub : X ⊆ M) : G.IsMatching X := ⟨fun e he => hm.1 e (sub he),fun e he f hf => hm.2 e (sub he) f (sub hf)⟩
private lemma glue {M N : Set E} (hm : G.IsMatching M) (hn : G.IsMatching N) (sep : ∀ e ∈ M, ∀ f ∈ N, ∀ v ∈ G.ends e, v ∉ G.ends f) : G.IsMatching (M ∪ N) := by
  refine ⟨fun e he => he.elim (hm.1 e) (hn.1 e),?_⟩
  rintro e (he|he) f (hf|hf) v hv hw
  · exact hm.2 _ he _ hf _ hv hw
  · exact (sep e he f hf v hv hw).elim
  · exact (sep f hf e he v hw hv).elim
  · exact hn.2 _ he _ hf _ hv hw
private abbrev both (M N : Set E) := SimpleGraph.fromEdgeSet (G.ends '' (M ∪ N))
private lemma connected {M N : Set E} {v w : V} (hm : G.IsMaximumMatching M) (hn : G.IsMaximumMatching N) (ex : ¬ G.Covers M v) (ey : ¬ G.Covers N w) (e : E) (he : G.ends e = s(v,w)) : (both G M N).Reachable v w := by
  classical
  let H := both G M N
  let A := {u : V | H.Reachable v u}
  let R := G.edgesWithin A
  have same (i : E) (hi : i ∈ M ∪ N) (u : V) (hu : u ∈ G.ends i) : i ∈ R ↔ u ∈ A := by
    refine ⟨fun h => h u hu,fun h z hz => ?_⟩
    by_cases eq : u = z
    · exact eq ▸ h
    · exact h.trans (show H.Adj u z from ⟨⟨i,hi,(Sym2.mem_and_mem_iff eq).mp ⟨hu,hz⟩⟩,eq⟩).reachable
  let I := M ∩ R; let O := M \ R; let I' := N ∩ R; let O' := N \ R
  have m (X : Set E) (hx : G.IsMatching X) : G.IsMatching (X ∩ R) ∧ G.IsMatching (X \ R) := ⟨restrict_match G hx Set.inter_subset_left,restrict_match G hx Set.diff_subset⟩
  have mix (X Y : Set E) (hx : G.IsMatching X) (hy : G.IsMatching Y) (ys : Y ⊆ M ∪ N) : G.IsMatching ((X ∩ R) ∪ (Y \ R)) := glue G (m X hx).1 (m Y hy).2 (fun i hi j hj u hu hv => hj.2 ((same j (ys hj.1) u hv).mpr (hi.2 u hu)))
  have dis (X Y : Set E) : Disjoint (X ∩ R) (Y \ R) := Set.disjoint_left.mpr fun _ h h' => h'.2 h.2
  have split (X : Set E) : X.ncard = (X ∩ R).ncard + (X \ R).ncard := by rw [← Set.ncard_union_eq (dis X X)]; congr 1; ext x; simp
  have mx := mix M N hm.1 hn.1 Set.subset_union_right
  have my := mix N M hn.1 hm.1 Set.subset_union_left
  have b := hm.2 _ mx; have c := hn.2 _ my
  rw [Set.ncard_union_eq (dis M N),split M] at b; rw [Set.ncard_union_eq (dis N M),split N] at c
  let K := I ∪ O'
  have size : K.ncard = M.ncard := by rw [split M]; change ((M ∩ R) ∪ (N \ R)).ncard = _; rw [Set.ncard_union_eq (dis M N)]; omega
  by_contra no
  have av : v ∈ A := .rfl
  have xv : ¬ G.Covers K v := by rintro ⟨i,(hi|hi),hv⟩; exact ex ⟨i,hi.1,hv⟩; exact hi.2 ((same i (Or.inr hi.1) v hv).mpr av)
  have xw : ¬ G.Covers K w := by rintro ⟨i,(hi|hi),hw⟩; exact no (hi.2 w hw); exact ey ⟨i,hi.1,hw⟩
  have neq : v ≠ w := fun eq => no (eq ▸ av)
  have solo : G.IsMatching {e} := ⟨by simp [he,neq],by simp⟩
  have bigger := glue G solo mx (by rintro _ (rfl : _ = e) j hj u hu hv; rw [he,Sym2.mem_iff] at hu; rcases hu with rfl|rfl; exact xv ⟨j,hj,hv⟩; exact xw ⟨j,hj,hv⟩)
  have eout : e ∉ K := fun h => xv ⟨e,h,he ▸ Sym2.mem_mk_left ..⟩
  have lim := hm.2 _ bigger; change ({e} ∪ K).ncard ≤ M.ncard at lim; rw [Set.singleton_union,Set.ncard_insert_of_notMem eout,size] at lim; omega
private lemma lift {M N : Set E} {v w : V} (p : (both G M N).Walk v w) : ∃ P : G.Path v w, P.nodes = p.support ∧ ∀ i ∈ P.edges, i ∈ M ∪ N := by
  induction p with
  | nil => exact ⟨.nil _,rfl,by simp [Multigraph.Path.edges]⟩
  | @cons u v w h p ih =>
    obtain ⟨i,hi,ends⟩ := h.1; obtain ⟨P,hp,ok⟩ := ih
    exact ⟨.cons i ends P,by simp [Multigraph.Path.nodes,hp],by simpa [Multigraph.Path.edges] using And.intro hi ok⟩

private lemma head_node {u w : V} (P : G.Path u w) : u ∈ P.nodes := by cases P <;> simp [Multigraph.Path.nodes]
private lemma end_node {u w : V} (P : G.Path u w) : P.nodes.getLast? = some w := by
  induction P with
  | nil => rfl
  | cons _ _ P ih => simp [Multigraph.Path.nodes,List.getLast?_cons,ih]
private lemma sizes {u w : V} (P : G.Path u w) : P.nodes.length = P.edges.length + 1 := by induction P <;> simp_all [Multigraph.Path.nodes,Multigraph.Path.edges]
private lemma inc_nodes {u w : V} (P : G.Path u w) {e : E} (mem : e ∈ P.edges) : ∀ t ∈ G.ends e, t ∈ P.nodes := by
  induction P with
  | nil => simp [Multigraph.Path.edges] at mem
  | @cons u v w i hi P ih =>
    intro t ht; rcases List.mem_cons.mp mem with rfl|later
    · rw [hi,Sym2.mem_iff] at ht; rcases ht with rfl|rfl; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (head_node G P)
    · exact List.mem_cons_of_mem _ (ih later _ ht)
private lemma edge_distinct {u w : V} (P : G.Path u w) (nd : P.nodes.Nodup) : P.edges.Nodup := by
  induction P with
  | nil => exact .nil
  | @cons u v w e he P ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp nd
    exact List.nodup_cons.mpr ⟨fun h => hx (inc_nodes G P h u (he ▸ Sym2.mem_mk_left ..)),ih hn⟩
private lemma pairs {M N : Set E} (hm : G.IsMatching M) (hn : G.IsMatching N) {u w : V} (P : G.Path u w)
    (nd : P.nodes.Nodup) (allE : ∀ i ∈ P.edges, i ∈ M ∪ N) (first : ∀ i ∈ P.edges.head?, i ∉ M) (stop : ¬ G.Covers N w) :
    ∃ F : Set E, F ⊆ M ∧ (∀ i ∈ F, ∀ t ∈ G.ends i, t ∈ P.nodes ∧ t ≠ u) ∧ (∀ t ∈ P.nodes, t ≠ u → G.Covers F t) ∧ P.edges.length = 2*F.ncard := by
  classical
  cases P with
  | nil => exact ⟨∅,by simp,by simp,by simp [Multigraph.Path.nodes],by simp [Multigraph.Path.edges]⟩
  | @cons u v w a ha P =>
    have na := (allE a List.mem_cons_self).resolve_left (first a rfl)
    cases P with
    | nil => exact (stop ⟨a,na,ha ▸ Sym2.mem_mk_right ..⟩).elim
    | @cons v z w b hb P =>
      have ed := edge_distinct G (.cons a ha (.cons b hb P)) nd
      obtain ⟨ux,nv⟩ := List.nodup_cons.mp nd; obtain ⟨vx,nr⟩ := List.nodup_cons.mp nv
      have uv : u ≠ v := fun eq => ux (eq ▸ List.mem_cons_self)
      have uz (t : V) (h : t ∈ P.nodes) : t ≠ u := fun eq => ux (eq ▸ List.mem_cons_of_mem v h)
      have bm := (allE b (List.mem_cons_of_mem a List.mem_cons_self)).resolve_right (fun nb => (List.nodup_cons.mp ed).1 ((hn.2 _ na _ nb v (ha ▸ Sym2.mem_mk_right ..) (hb ▸ Sym2.mem_mk_left ..)) ▸ List.mem_cons_self))
      have suffixAll (i : E) (hi : i ∈ P.edges) := allE i (List.mem_cons_of_mem a (List.mem_cons_of_mem b hi))
      have next : ∀ i ∈ P.edges.head?, i ∉ M := by
        intro i hi im; have hmem := List.mem_of_mem_head? hi
        have zi : z ∈ G.ends i := by cases P with | nil => cases hi | cons j hj Q => have eq : j = i := Option.some.inj hi; subst i; rw [hj]; exact Sym2.mem_mk_left ..
        exact (List.nodup_cons.mp (List.nodup_cons.mp ed).2).1 ((hm.2 _ im _ bm z zi (hb ▸ Sym2.mem_mk_right ..)) ▸ hmem)
      obtain ⟨F,sub,inside,cover,size⟩ := pairs hm hn P nr suffixAll next stop
      have notF : b ∉ F := fun h => vx (inside _ h v (hb ▸ Sym2.mem_mk_left ..)).1
      refine ⟨insert b F,Set.insert_subset bm sub,?_,?_,?_⟩
      · rintro i (rfl|hi) t ht
        · rw [hb,Sym2.mem_iff] at ht; rcases ht with rfl|rfl
          · exact ⟨by simp [Multigraph.Path.nodes],uv.symm⟩
          · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (head_node G P)),uz _ (head_node G P)⟩
        · have hh := (inside _ hi t ht).1; exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh),uz _ hh⟩
      · intro t ht ne; rcases List.mem_cons.mp ht with eq|other
        · exact (ne eq).elim
        · rcases List.mem_cons.mp other with rfl|ht
          · exact ⟨b,Set.mem_insert _ _,hb ▸ Sym2.mem_mk_left ..⟩
          · by_cases eq : t = z
            · exact ⟨b,Set.mem_insert _ _,eq ▸ hb ▸ Sym2.mem_mk_right ..⟩
            · obtain ⟨i,hi,hv⟩ := cover t ht eq; exact ⟨i,Set.mem_insert_of_mem _ hi,hv⟩
      · simp [Multigraph.Path.edges,Set.ncard_insert_of_notMem notF,size]; omega
termination_by P.edges.length
decreasing_by subst_vars; simp [Multigraph.Path.edges]

private lemma match_le {M : Set E} (h : G.IsMatching M) : M.ncard ≤ G.matchingNumber := by
  apply le_csSup _ (show M.ncard ∈ {n : ℕ | ∃ B : Set E, G.IsMatching B ∧ B.ncard = n} from ⟨M,h,rfl⟩)
  exact ⟨Nat.card E,fun n ⟨B,_,eq⟩ => eq ▸ Set.ncard_le_card B⟩
private lemma match_best {M : Set E} (h : G.IsMaximumMatching M) : G.matchingNumber = M.ncard := by
  refine le_antisymm (csSup_le ⟨M.ncard,M,h.1,rfl⟩ ?_) (match_le G h.1); rintro n ⟨K,hK,rfl⟩; exact h.2 _ hK
private lemma outside {M F : Set E} {A : Set V} {v : V} (m : G.IsMatching M) (ex : ¬ G.Covers M v) (sub : F ⊆ M) (cov : ∀ t ∈ A, t ≠ v → G.Covers F t) : ∃ K, (G.shrink A).IsMatching K ∧ ¬ (G.shrink A).Covers K none ∧ K.ncard + F.ncard = M.ncard := by
  classical
  let B := M \ F
  have out (i : E) (hi : i ∈ B) (t : V) (ht : t ∈ G.ends i) : t ∉ A := by
    intro ta; by_cases eq : t = v
    · exact ex ⟨i,hi.1,eq ▸ ht⟩
    · obtain ⟨j,hj,hu⟩ := cov t ta eq; exact hi.2 ((m.2 _ hi.1 _ (sub hj) t ht hu) ▸ hj)
  let π (t : V) : Option {t : V // t ∉ A} := if h : t ∈ A then none else some ⟨t,h⟩
  let K : Set {i : E // i ∉ G.edgesWithin A} := {i | i.val ∈ B}
  have back (i : E) (hi : i ∈ B) : i ∉ G.edgesWithin A := by
    intro h; induction eq : G.ends i using Sym2.inductionOn with | _ x y => exact out i hi x (eq ▸ Sym2.mem_mk_left ..) (h x (eq ▸ Sym2.mem_mk_left ..))
  have size : K.ncard = B.ncard := by
    rw [← Set.ncard_image_of_injective K Subtype.val_injective]; congr 1; ext i; exact ⟨fun ⟨j,hj,eq⟩ => eq ▸ hj,fun hi => ⟨⟨i,back i hi⟩,hi,rfl⟩⟩
  refine ⟨K,⟨?_,?_⟩,?_,size ▸ Set.ncard_sdiff_add_ncard_of_subset sub⟩
  · intro i hi diag; change (Sym2.map π (G.ends i.val)).IsDiag at diag
    have orig := m.1 i.val (show i.val ∈ B from hi).1
    induction eq : G.ends i.val using Sym2.inductionOn with
    | _ x y =>
      have xout := out _ hi x (eq ▸ Sym2.mem_mk_left ..); have yout := out _ hi y (eq ▸ Sym2.mem_mk_right ..)
      rw [eq,Sym2.map_mk,Sym2.mk_isDiag_iff] at diag
      rw [eq,Sym2.mk_isDiag_iff] at orig; exact orig (by simpa [π,xout,yout] using diag)
  · intro i hi j hj t hit hjt
    obtain ⟨a,ha,aa⟩ := Sym2.mem_map.mp (show t ∈ (G.ends i.val).map π from hit)
    obtain ⟨b,hb,bb⟩ := Sym2.mem_map.mp (show t ∈ (G.ends j.val).map π from hjt)
    have eq : a=b := by simpa [π,out _ hi _ ha,out _ hj _ hb] using aa.trans bb.symm
    exact Subtype.ext (m.2 _ (show i.val ∈ B from hi).1 _ (show j.val ∈ B from hj).1 a ha (eq ▸ hb))
  · rintro ⟨i,hi,hv⟩; obtain ⟨a,ha,eq⟩ := Sym2.mem_map.mp (show none ∈ (G.ends i.val).map π from hv); simpa [π,out _ hi _ ha] using eq

end TightBlossom
open TightBlossom
open CombOpt.TutteBerge

theorem solution {V E : Type*} [Finite V] [Finite E] (G : CombOpt.TutteBerge.Multigraph V E) {v w : V} (e : E)
    (he : G.ends e = s(v, w)) (hv : G.IsInessential v) (hw : G.IsInessential w) :
    ∃ (x : V) (C : G.Path x x), C.IsTight ∧ e ∈ C.edgeSet ∧
      (G.shrink C.nodeSet).IsInessential none := by
  classical
  obtain ⟨M,hm,ex⟩ := hv; obtain ⟨N,hn,ey⟩ := hw
  obtain ⟨walk,simple⟩ := (connected G hm hn ex ey e he).exists_isPath
  obtain ⟨P,verts,allE⟩ := lift G walk
  have nd : P.nodes.Nodup := verts ▸ simple.support_nodup
  have fi : ∀ i ∈ P.edges.head?, i ∉ M := by
    intro i hi im; apply ex ⟨i,im,?_⟩; cases P with | nil => cases hi | cons j hj T => have eq : j = i := Option.some.inj hi; subst i; rw [hj]; exact Sym2.mem_mk_left ..
  obtain ⟨F,sub,_,cover,size⟩ := pairs G hm.1 hn.1 P nd allE fi ey
  let C : G.Path w w := .cons e (he.trans Sym2.eq_swap) P
  have wlast := end_node G P
  have wmem := List.mem_of_getLast? wlast
  have nodes : C.nodeSet = P.nodeSet := by ext z; change z ∈ w :: P.nodes ↔ z ∈ P.nodes; simp only [List.mem_cons]; constructor; rintro (rfl|h); exact wmem; exact h; exact Or.inr
  have nodup : C.nodes.dropLast.Nodup := by
    let L := P.nodes.dropLast
    have eq : L ++ [w] = P.nodes := List.dropLast_append_getLast? _ wlast
    change (w :: P.nodes).dropLast.Nodup
    rw [← eq] at nd ⊢
    change ((w :: L) ++ [w]).dropLast.Nodup
    rw [List.dropLast_concat]; obtain ⟨hL,_,hw⟩ := List.nodup_append.mp nd
    exact List.nodup_cons.mpr ⟨fun h => hw w h w List.mem_cons_self rfl,hL⟩
  have en : e ∉ P.edges := fun h => (allE e h).elim (fun m => ex ⟨e,m,he ▸ Sym2.mem_mk_left ..⟩) (fun n => ey ⟨e,n,he ▸ Sym2.mem_mk_right ..⟩)
  have odd : C.IsOddCircuit := ⟨⟨List.nodup_cons.mpr ⟨en,edge_distinct G P nd⟩,nodup,by simp [C,Multigraph.Path.length,Multigraph.Path.edges]⟩,⟨F.ncard,by simp [C,Multigraph.Path.length,Multigraph.Path.edges,size]⟩⟩
  have count : C.nodeSet.ncard = 2*F.ncard + 1 := by
    have coe : P.nodeSet = (P.nodes.toFinset : Set V) := by ext z; simp [Multigraph.Path.nodeSet]
    rw [nodes,coe,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd,sizes G P,size]
  obtain ⟨K,km,kx,ks⟩ := outside G hm.1 ex sub (A := C.nodeSet) (by rw [nodes]; exact cover)
  have bound := (eq_5_2 G C odd).1
  rw [count,match_best G hm] at bound; push_cast at bound
  have kmax := match_le (G.shrink C.nodeSet) km
  have countQ : (K.ncard : ℚ) + F.ncard = M.ncard := by exact_mod_cast ks
  have upper : (G.shrink C.nodeSet).matchingNumber ≤ K.ncard := by exact_mod_cast (show ((G.shrink C.nodeSet).matchingNumber : ℚ) ≤ (K.ncard : ℚ) by linarith)
  have equal := le_antisymm upper kmax
  refine ⟨w,C,⟨odd,?_⟩,List.mem_cons_self,⟨K,⟨km,fun B hb => (match_le _ hb).trans upper⟩,kx⟩⟩
  rw [count,match_best G hm,equal,← ks]; push_cast; ring
