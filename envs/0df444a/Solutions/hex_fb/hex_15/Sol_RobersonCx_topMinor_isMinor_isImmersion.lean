-- Prove2me | solution 1 for RobersonCx.topMinor_isMinor_isImmersion
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-28T05:40:28.940799+00:00
-- url     : https://prove2.me/submissions/a519890f-f16d-4b81-a45e-9aab7e3df2aa

import Definitions.hex_32.hex_14.Def_HadwigerConj_Defs
import Definitions.hex_53.hex_48.Def_RobersonCx_IsImmersion
import Definitions.hex_29.hex_30.Def_RobersonCx_IsTopMinor

set_option autoImplicit false

open RobersonCx

private theorem dropped_internal {V : Type} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hp : p.IsPath) (hne : u ≠ v) (hx : x ∈ p.dropLast.support) :
    x ∈ p.support ∧ x ≠ v := by
  have hn := p.support_dropLast (SimpleGraph.Walk.not_nil_of_ne hne)
  rw [hn] at hx
  have hp' := hp.support_nodup
  rw [← p.dropLast_support_concat] at hp'
  exact ⟨p.dropLast_support_concat ▸ List.mem_append_left _ hx,
    (List.nodup_append.1 hp').2.2 x hx v (by simp)⟩


private theorem sameEdge {W : Type} {a b x y : W} (hne : x ≠ y)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) : s(x,y) = s(a,b) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hne rfl).elim
  · rfl
  · exact Sym2.eq_iff.2 (.inr ⟨rfl,rfl⟩)
  · exact (hne rfl).elim

theorem solution {W V : Type} [Finite W] [Finite V] (H : SimpleGraph W)
    (G : SimpleGraph V) (h : IsTopMinor H G) :
    HadwigerConj.IsMinor H G ∧ IsImmersion H G := by
  classical
  obtain ⟨ι, P, inj, paths, branch, shared⟩ := h
  have pair_exists (e : Sym2 W) : ∃ z : W × W, s(z.1, z.2) = e := by
    rcases e with ⟨a,b⟩
    exact ⟨(a,b), rfl⟩
  choose orient orient_eq using pair_exists
  have end_ne {x y : W} (he : H.Adj x y) : ι x ≠ ι y := fun eq => he.ne (inj eq)
  have avoids_branch {x y : W} (he : H.Adj x y) {z : V}
      (hz : z ∈ (P x y he).support) (hx : z ≠ ι x) (hy : z ≠ ι y) (c : W)
      (eq : z = ι c) : False := by
    rcases branch x y he z hz c eq with rfl | rfl
    · exact hx eq
    · exact hy eq
  let M (a : W) : Set V :=
    {z | z = ι a ∨ ∃ b : W, ∃ he : H.Adj a b,
      orient (s(a,b)) = (a,b) ∧ z ∈ (P a b he).dropLast.support}
  have image_mem (a : W) : ι a ∈ M a := .inl rfl
  have branch_case {a : W} {z : V} (hz : z ∈ M a) :
      z = ι a ∨ ∃ b : W, ∃ he : H.Adj a b,
        orient (s(a,b)) = (a,b) ∧ z ∈ (P a b he).support ∧ z ≠ ι a ∧ z ≠ ι b := by
    by_cases eq : z = ι a
    · exact .inl eq
    · have hm : z = ι a ∨ ∃ b : W, ∃ he : H.Adj a b,
          orient (s(a,b)) = (a,b) ∧ z ∈ (P a b he).dropLast.support := hz
      obtain ⟨b,he,dir,hp⟩ := hm.resolve_left eq
      have hq := dropped_internal (P a b he) (paths _ _ _) (end_ne he) hp
      exact .inr ⟨b,he,dir,hq.1,eq,hq.2⟩
  refine ⟨⟨M, ?_, ?_, ?_⟩, ⟨ι, P, inj, paths, ?_⟩⟩
  · intro a
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨⟨ι a, image_mem a⟩, ?_⟩
    rintro ⟨z,hz⟩
    have hm : z = ι a ∨ ∃ b : W, ∃ he : H.Adj a b,
        orient (s(a,b)) = (a,b) ∧ z ∈ (P a b he).dropLast.support := hz
    rcases hm with eq | ⟨b,he,dir,hp⟩
    · have hs : (⟨z,hz⟩ : M a) = ⟨ι a,image_mem a⟩ := Subtype.ext eq
      rw [hs]
    · let p := (P a b he).dropLast
      let q := p.takeUntil z hp
      apply SimpleGraph.Walk.reachable (q.induce (M a) ?_)
      intro v hv
      exact .inr ⟨b,he,dir,p.support_takeUntil_subset_support hp hv⟩
  · intro a b hne
    refine Set.disjoint_left.2 ?_
    intro z hz hz'
    rcases branch_case hz with im | ⟨x,e,d,hp,ha,hx⟩ <;>
      rcases branch_case hz' with im' | ⟨y,e',d',hq,hb,hy⟩
    · exact hne (inj (im.symm.trans im'))
    · exact avoids_branch e' hq hb hy _ im
    · exact avoids_branch e hp ha hx _ im'
    · have diff : s(a,x) ≠ s(b,y) := by
        intro eq
        have hpairs := d.symm.trans ((congrArg orient eq).trans d')
        exact hne (congrArg Prod.fst hpairs)
      obtain ⟨c,eq⟩ := shared a x e b y e' diff z hp hq
      exact avoids_branch e hp ha hx c eq
  · have oriented_edge (a b : W) (he : H.Adj a b) (hd : orient (s(a,b)) = (a,b)) :
        ∃ u ∈ M a, ∃ v ∈ M b, G.Adj u v := by
      let p := P a b he
      have hn : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne (end_ne he)
      have hp : p.penultimate ∈ p.dropLast.support := by
        rw [p.support_dropLast hn]
        exact SimpleGraph.Walk.penultimate_mem_dropLast_support hn
      exact ⟨p.penultimate, .inr ⟨b,he,hd,hp⟩, ι b, image_mem b, SimpleGraph.Walk.adj_penultimate hn⟩
    intro a b he
    rcases Sym2.eq_iff.1 (orient_eq (s(a,b))) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact oriented_edge a b he (Prod.ext h₁ h₂)
    · have hd : orient (s(b,a)) = (b,a) := by
        rw [show s(b,a) = s(a,b) from Sym2.eq_iff.2 (.inr ⟨rfl,rfl⟩)]
        exact Prod.ext h₁ h₂
      obtain ⟨u,hu,v,hv,hadj⟩ := oriented_edge b a he.symm hd
      exact ⟨v,hv,u,hu,hadj.symm⟩
  · intro a b he a' b' he' different
    apply List.disjoint_left.2
    intro e hp hq
    rcases e with ⟨u,v⟩
    have hu := (P a b he).fst_mem_support_of_mem_edges hp
    have hv := (P a b he).snd_mem_support_of_mem_edges hp
    have hu' := (P a' b' he').fst_mem_support_of_mem_edges hq
    have hv' := (P a' b' he').snd_mem_support_of_mem_edges hq
    obtain ⟨x,ex⟩ := shared a b he a' b' he' different u hu hu'
    obtain ⟨y,ey⟩ := shared a b he a' b' he' different v hv hv'
    have hne : x ≠ y := by
      intro eq
      have hadj := (SimpleGraph.mem_edgeSet G).1 ((P a b he).edges_subset_edgeSet hp)
      exact hadj.ne (ex.trans ((congrArg ι eq).trans ey.symm))
    have hab := sameEdge hne (branch a b he u hu x ex) (branch a b he v hv y ey)
    have hab' := sameEdge hne (branch a' b' he' u hu' x ex) (branch a' b' he' v hv' y ey)
    exact different (hab.symm.trans hab')
