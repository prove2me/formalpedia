-- Prove2me | solution 2 for ArcKayles192.PSPACE.claim_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:06:05.941838+00:00
-- url     : https://prove2.me/submissions/793d3e32-f97e-46cb-85f9-9bcdb2ae7bfd

import Mathlib
import Definitions.hex_a9.hex_9c.Def_ArcKayles192_PSPACE_Game
import Definitions.hex_8a.hex_67.Def_ArcKayles192_PSPACE_PosCNF
import Definitions.hex_15.hex_3a.Def_ArcKayles192_PSPACE_Construction
import Theorems.hex_8d.hex_51.Thm_ArcKayles192_PSPACE_lemma_3
import Theorems.hex_20.hex_89.Thm_ArcKayles192_PSPACE_lemma_6

open ArcKayles192.PSPACE

namespace ArcKayles192.PSPACE.CombAux

section Game
variable {V : Type*} [DecidableEq V]

def remove (S : Finset V) (u v : V) : Finset V := S \ {u, v}

@[simp] theorem remove_mem (S : Finset V) (u v w : V) :
    w ∈ remove S u v ↔ w ≠ v ∧ w ≠ u ∧ w ∈ S := by
  simp only [remove, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem remove_subset (S : Finset V) (u v : V) : remove S u v ⊆ S := Finset.sdiff_subset

theorem remove_swap (S : Finset V) (u w : V) : remove S u w = remove S w u := by
  simp [remove, Finset.pair_comm]

theorem remove_card_lt (S : Finset V) {u : V} (v : V) (hu : u ∈ S) :
    (remove S u v).card < S.card := card_sdiff_pair_lt v hu

theorem winning_iff_move (G : SimpleGraph V) (S : Finset V) :
    FirstPlayerWins G S ↔ ∃ u ∈ S, ∃ w ∈ S, G.Adj u w ∧ ¬ FirstPlayerWins G (remove S u w) := by
  rw [FirstPlayerWins]
  constructor
  · rintro ⟨u, v, ⟨hu, hv, ha⟩, h⟩
    exact ⟨u, hu, v, hv, ha, h⟩
  · rintro ⟨u, hu, v, hv, ha, h⟩
    exact ⟨u, v, ⟨hu, hv, ha⟩, h⟩

theorem losing_iff_zero (G : SimpleGraph V) (S : Finset V) :
    ¬ FirstPlayerWins G S ↔ sg G S = 0 := lemma_3 G S

lemma sg_eq' (G : SimpleGraph V) (S : Finset V) :
    sg G S = mex {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x} := by
  rw [sg]

lemma opt_finite (G : SimpleGraph V) (S : Finset V) :
    {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}.Finite := by
  apply Set.Finite.subset ((S ×ˢ S).finite_toSet.image (fun p : V × V => sg G (S \ {p.1, p.2})))
  rintro x ⟨u, v, ⟨hu, hv, _⟩, rfl⟩
  exact ⟨(u, v), by simp [hu, hv], rfl⟩

lemma sg_char (G : SimpleGraph V) (S : Finset V) :
    (∀ i < sg G S, ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ sg G (remove S u v) = i) ∧
    (∀ u v, u ∈ S → v ∈ S → G.Adj u v → sg G (remove S u v) ≠ sg G S) := by
  have hne : ({x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}ᶜ).Nonempty :=
    (opt_finite G S).infinite_compl.nonempty
  have hmex : sg G S =
      sInf {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}ᶜ := by
    rw [sg_eq']; rfl
  constructor
  · intro i hi
    rw [hmex] at hi
    by_contra hcon
    have hmem : i ∈ {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}ᶜ := by
      intro ⟨u, v, ⟨hu, hv, ha⟩, h⟩
      exact hcon ⟨u, hu, v, hv, ha, h⟩
    exact absurd (Nat.sInf_le hmem) (by omega)
  · intro u v hu hv ha h
    have hmem : sg G S ∈
        {x | ∃ u v, ∃ _ : u ∈ S ∧ v ∈ S ∧ G.Adj u v, sg G (S \ {u, v}) = x}ᶜ := by
      rw [hmex]; exact Nat.sInf_mem hne
    exact hmem ⟨u, v, ⟨hu, hv, ha⟩, h⟩

lemma sg_eq_of (G : SimpleGraph V) (S : Finset V) (x : ℕ)
    (h1 : ∀ i < x, ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ sg G (remove S u v) = i)
    (h2 : ∀ u v, u ∈ S → v ∈ S → G.Adj u v → sg G (remove S u v) ≠ x) : sg G S = x := by
  obtain ⟨c1, c2⟩ := sg_char G S
  rcases lt_trichotomy (sg G S) x with h | h | h
  · obtain ⟨u, hu, v, hv, ha, he⟩ := h1 _ h
    exact absurd he (c2 u v hu hv ha)
  · exact h
  · obtain ⟨u, hu, v, hv, ha, he⟩ := c1 _ h
    exact absurd he (h2 u v hu hv ha)

theorem remove_union_left (S T : Finset V)
    (hd : Disjoint S T) (u v : V) (hu : u ∈ S) (hv : v ∈ S) :
    remove (S ∪ T) u v = remove S u v ∪ T := by
  have huT : u ∉ T := Finset.disjoint_left.mp hd hu
  have hvT : v ∉ T := Finset.disjoint_left.mp hd hv
  ext x
  simp only [remove_mem, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr h3
  · rintro (⟨h1, h2, h3⟩ | h3)
    · exact ⟨h1, h2, Or.inl h3⟩
    · exact ⟨fun h => hvT (h ▸ h3), fun h => huT (h ▸ h3), Or.inr h3⟩

theorem disjoint_union (G : SimpleGraph V)
    (S T : Finset V) (hd : Disjoint S T)
    (hn : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
    sg G (S ∪ T) = (sg G S) ^^^ (sg G T) := by
  induction hsize : S.card + T.card using Nat.strong_induction_on generalizing S T with
  | h n ih =>
    have leftChild (u v : V) (hu : u ∈ S) (hv : v ∈ S) :
        sg G (remove (S ∪ T) u v) = (sg G (remove S u v)) ^^^ (sg G T) := by
      rw [remove_union_left S T hd u v hu hv]
      apply ih ((remove S u v).card + T.card)
      · have hlt : (remove S u v).card < S.card := remove_card_lt S v hu
        omega
      · exact hd.mono_left (remove_subset S u v)
      · intro x hx y hy
        exact hn x (remove_subset S u v hx) y hy
      · rfl
    have rightChild (u v : V) (hu : u ∈ T) (hv : v ∈ T) :
        sg G (remove (S ∪ T) u v) = (sg G S) ^^^ (sg G (remove T u v)) := by
      rw [Finset.union_comm S T, remove_union_left T S hd.symm u v hu hv,
        Finset.union_comm (remove T u v) S]
      apply ih (S.card + (remove T u v).card)
      · have hlt : (remove T u v).card < T.card := remove_card_lt T v hu
        omega
      · exact hd.mono_right (remove_subset T u v)
      · intro x hx y hy
        exact hn x hx y (remove_subset T u v hy)
      · rfl
    have cases (u v : V) (hu : u ∈ S ∪ T) (hv : v ∈ S ∪ T) (he : G.Adj u v) :
        (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) := by
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv
      · exact Or.inl ⟨hu, hv⟩
      · exact absurd he (hn u hu v hv)
      · exact absurd he.symm (hn v hv u hu)
      · exact Or.inr ⟨hu, hv⟩
    apply sg_eq_of
    · intro i hi
      rcases Nat.lt_xor_cases hi with hleft | hright
      · obtain ⟨u, hu, v, hv, he, hh⟩ := (sg_char G S).1 _ hleft
        refine ⟨u, Finset.mem_union_left T hu, v, Finset.mem_union_left T hv, he, ?_⟩
        rw [leftChild u v hu hv, hh]
        exact Nat.xor_xor_cancel_right _ _
      · obtain ⟨u, hu, v, hv, he, hh⟩ := (sg_char G T).1 _ hright
        refine ⟨u, Finset.mem_union_right S hu, v, Finset.mem_union_right S hv, he, ?_⟩
        rw [rightChild u v hu hv, hh]
        rw [Nat.xor_comm (sg G S), Nat.xor_xor_cancel_right]
    · intro u v hu hv he hh
      rcases cases u v hu hv he with ⟨huS, hvS⟩ | ⟨huT, hvT⟩
      · rw [leftChild u v huS hvS] at hh
        have hc := congrArg (fun x => x ^^^ (sg G T)) hh
        simp only [Nat.xor_xor_cancel_right] at hc
        exact (sg_char G S).2 u v huS hvS he hc
      · rw [rightChild u v huT hvT] at hh
        have hc := congrArg (fun x => (sg G S) ^^^ x) hh
        simp only [Nat.xor_xor_cancel_left] at hc
        exact (sg_char G T).2 u v huT hvT he hc

structure Partition (G : SimpleGraph V) (S L R I : Finset V) : Prop where
  cover : S = L ∪ R ∪ I
  left_right : Disjoint L R
  left_independent : Disjoint L I
  right_independent : Disjoint R I
  left_stable : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v
  right_stable : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v
  independent_stable : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v
  complete : ∀ u ∈ L, ∀ v ∈ R, G.Adj u v
  pendant : ∀ u ∈ L ∪ R, ∃ v ∈ I, G.Adj u v ∧ ∀ w ∈ S, G.Adj v w → w = u

theorem value_eq (G : SimpleGraph V) (S L R I : Finset V) (h : Partition G S L R I) :
    sg G S = g L.card R.card := by
  apply lemma_6 G S L R I h.cover.symm
  · exact Finset.disjoint_union_left.mpr ⟨h.left_independent, h.right_independent⟩
  · intro u hu w hw
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hw with hw | hw
    · have hwR : w ∉ R := Finset.disjoint_left.mp h.left_right hw
      exact ⟨fun ha => absurd ha (h.left_stable u hu w hw), fun hh => absurd (hh.mp hu) hwR⟩
    · exact ⟨fun _ => ⟨fun _ => hw, fun _ => hu⟩, fun _ => h.complete u hu w hw⟩
    · have huL : u ∉ L := Finset.disjoint_right.mp h.left_right hu
      have hwR : w ∉ R := Finset.disjoint_left.mp h.left_right hw
      exact ⟨fun _ => ⟨fun hh => absurd hh huL, fun hh => absurd hh hwR⟩,
        fun _ => (h.complete w hw u hu).symm⟩
    · have huL : u ∉ L := Finset.disjoint_right.mp h.left_right hu
      exact ⟨fun ha => absurd ha (h.right_stable u hu w hw), fun hh => absurd (hh.mpr hw) huL⟩
  · exact h.independent_stable
  · exact h.pendant

theorem winning_of_value_ne_zero (G : SimpleGraph V) (S : Finset V) (h : sg G S ≠ 0) :
    FirstPlayerWins G S := by
  by_contra hn
  exact h ((losing_iff_zero G S).mp hn)

theorem winning_of_zero_reply (G : SimpleGraph V)
    (S : Finset V) (u v : V) (hu : u ∈ S) (hv : v ∈ S) (he : G.Adj u v)
    (hz : sg G (remove S u v) = 0) : FirstPlayerWins G S :=
  (winning_iff_move G S).mpr ⟨u, hu, v, hv, he, (losing_iff_zero G _).mpr hz⟩

end Game

end ArcKayles192.PSPACE.CombAux

open ArcKayles192.PSPACE

namespace ArcKayles192.PSPACE.CombAux

abbrev Vertex (φ : PosCNF) := Vtx φ.n φ.m

def vertexEdge (φ : PosCNF) (x w : Vertex φ) : Prop :=
  (x = .s ∧ w = .t) ∨
  (∃ j, x = .s ∧ w = .a j) ∨
  (∃ j, x = .a j ∧ w = .b j) ∨
  (∃ j i, x = .b j ∧ w = .v i) ∨
  (∃ i, x = .v i ∧ w = .ti i) ∨
  (∃ i : Fin φ.n, x = .v (vIdx φ.m i) ∧ w = .f i) ∨
  (∃ j : Fin φ.m, ∃ i ∈ φ.clause j, x = .b j ∧ w = .f i) ∨
  (∃ i, x = .s ∧ w = .y i) ∨
  (∃ i, x = .y i ∧ w = .z i)

theorem edgeRel_iff {φ : PosCNF} (x w : Vertex φ) : edgeRel φ x w ↔ vertexEdge φ x w := by
  cases x <;> cases w <;> simp [edgeRel, vertexEdge, eq_comm]

theorem gphi_adj {φ : PosCNF} (x w : Vertex φ) :
    (Gphi φ).Adj x w ↔ x ≠ w ∧ (vertexEdge φ x w ∨ vertexEdge φ w x) := by
  simp only [Gphi, SimpleGraph.fromRel_adj, edgeRel_iff]

theorem adj_s {φ : PosCNF} (w : Vertex φ) :
    (Gphi φ).Adj .s w ↔ w = .t ∨ (∃ j, w = .a j) ∨ (∃ i, w = .y i) := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_t {φ : PosCNF} (w : Vertex φ) :
    (Gphi φ).Adj .t w ↔ w = .s := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_a {φ : PosCNF} (j : Fin φ.m) (w : Vertex φ) :
    (Gphi φ).Adj (.a j) w ↔ w = .s ∨ w = .b j := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_b {φ : PosCNF} (j : Fin φ.m) (w : Vertex φ) :
    (Gphi φ).Adj (.b j) w ↔ w = .a j ∨ (∃ i, w = .v i) ∨ (∃ i ∈ φ.clause j, w = .f i) := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_vt {φ : PosCNF} (i : Fin (Rc φ.n φ.m)) (w : Vertex φ) :
    (Gphi φ).Adj (.ti i) w ↔ w = .v i := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_y {φ : PosCNF} (i : Fin (Kc φ.n)) (w : Vertex φ) :
    (Gphi φ).Adj (.y i) w ↔ w = .s ∨ w = .z i := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

theorem adj_z {φ : PosCNF} (i : Fin (Kc φ.n)) (w : Vertex φ) :
    (Gphi φ).Adj (.z i) w ↔ w = .y i := by
  cases w <;> simp [gphi_adj, vertexEdge, eq_comm]

def sameVertexEdge {φ : PosCNF} (x w u v : Vertex φ) : Prop :=
  (x = u ∧ w = v) ∨ (x = v ∧ w = u)

def vertexRegular {φ : PosCNF} (x w : Vertex φ) : Prop :=
  (∃ i, sameVertexEdge x w (.v i) (.ti i)) ∨
  (∃ i, sameVertexEdge x w (.v (vIdx φ.m i)) (.f i)) ∨
  (∃ i, sameVertexEdge x w (.y i) (.z i))

theorem regular_iff {φ : PosCNF} (x w : Vertex φ) :
    vertexRegular x w ↔ IsAssignMove φ x w ∨ IsPassMove φ x w := by
  simp only [vertexRegular, sameVertexEdge, IsAssignMove, IsPassMove, Sym2.eq_iff]
  constructor
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩)
    · by_cases hin : i.val < φ.n
      · left
        refine ⟨⟨i.val, hin⟩, Or.inl ?_⟩
        have : vIdx φ.m (⟨i.val, hin⟩ : Fin φ.n) = i := Fin.ext rfl
        rw [this]; exact hi
      · right; left
        exact ⟨i, by omega, hi⟩
    · left; exact ⟨i, Or.inr hi⟩
    · right; right; exact ⟨i, hi⟩
  · rintro (⟨i, hi | hi⟩ | ⟨i, _, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨vIdx φ.m i, hi⟩
    · exact Or.inr (Or.inl ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr (Or.inr ⟨i, hi⟩)

abbrev VertexReachable (φ : PosCNF) := ReachableByAP φ

theorem VertexReachable.step' {φ : PosCNF} {S : Finset (Vertex φ)} {u w : Vertex φ}
    (h : VertexReachable φ S) (hu : u ∈ S) (hw : w ∈ S) (he : (Gphi φ).Adj u w)
    (hr : vertexRegular u w) : VertexReachable φ (remove S u w) :=
  ReachableByAP.step h hu hw he ((regular_iff u w).mp hr)

theorem reach_ind {φ : PosCNF} {P : Finset (Vertex φ) → Prop}
    (h0 : P Finset.univ)
    (hstep : ∀ S u w, VertexReachable φ S → P S → u ∈ S → w ∈ S → (Gphi φ).Adj u w →
      vertexRegular u w → P (remove S u w))
    {S : Finset (Vertex φ)} (hS : VertexReachable φ S) : P S := by
  induction hS with
  | start => exact h0
  | step h hu hw he hr ih => exact hstep _ _ _ h ih hu hw he ((regular_iff _ _).mpr hr)

structure RegularInvariant {φ : PosCNF} (S : Finset (Vertex φ)) : Prop where
  s_mem : Vtx.s ∈ S
  t_mem : Vtx.t ∈ S
  a_mem : ∀ j, Vtx.a j ∈ S
  b_mem : ∀ j, Vtx.b j ∈ S
  vt_mem : ∀ i, Vtx.v i ∈ S → Vtx.ti i ∈ S
  yz_mem : ∀ i, Vtx.y i ∈ S ↔ Vtx.z i ∈ S

theorem regular_invariant {φ : PosCNF} (S : Finset (Vertex φ))
    (h : VertexReachable φ S) : RegularInvariant S := by
  refine reach_ind ?_ ?_ h
  · constructor <;> simp
  · intro S u w _ ih _ _ _ hr
    rcases hr with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩ <;>
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      constructor
      · simpa using ih.s_mem
      · simpa using ih.t_mem
      · intro j; simpa using ih.a_mem j
      · intro j; simpa using ih.b_mem j
      · intro j hj
        simp only [remove_mem] at hj ⊢
        have hm := ih.vt_mem j hj.2.2
        simp_all
      · intro j
        simp only [remove_mem]
        have hm := ih.yz_mem j
        simp_all

end ArcKayles192.PSPACE.CombAux

open ArcKayles192.PSPACE

namespace ArcKayles192.PSPACE.CombAux

def isTail {φ : PosCNF} : Vertex φ → Bool
  | .y _ | .z _ => true
  | _ => false

def core {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Vertex φ) :=
  S.filter fun x => isTail x = false

def tail {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Vertex φ) :=
  S.filter fun x => isTail x = true

def liveV {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin (Rc φ.n φ.m)) :=
  Finset.univ.filter fun i => Vtx.v i ∈ S

def liveY {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin (Kc φ.n)) :=
  Finset.univ.filter fun i => Vtx.y i ∈ S

def liveB {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin φ.m) :=
  Finset.univ.filter fun j => Vtx.b j ∈ S

def liveZ {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Fin (Kc φ.n)) :=
  Finset.univ.filter fun i => Vtx.z i ∈ S

def coreB {φ : PosCNF} (Q : Finset (Fin φ.m)) : Finset (Vertex φ) := Q.image Vtx.b

def coreV {φ : PosCNF} (S : Finset (Vertex φ)) : Finset (Vertex φ) := (liveV S).image Vtx.v

def coreSel {φ : PosCNF} (Q : Finset (Fin φ.m)) : Vertex φ → Bool
  | .t | .a _ | .ti _ | .f _ => true
  | .b j => decide (j ∉ Q)
  | _ => false

def coreI {φ : PosCNF} (S : Finset (Vertex φ)) (Q : Finset (Fin φ.m)) :
    Finset (Vertex φ) := S.filter fun x => coreSel Q x = true

theorem rCount_eq {φ : PosCNF} (S : Finset (Vertex φ)) : rCount S = (liveV S).card := by
  have : S ∩ classV φ.n φ.m = (liveV S).image Vtx.v := by
    ext x; cases x <;> simp [classV, liveV]
  rw [rCount, this, Finset.card_image_of_injective _ (fun _ _ h => Vtx.v.inj h)]

theorem kCount_eq {φ : PosCNF} (S : Finset (Vertex φ)) : kCount S = (liveY S).card := by
  have : S ∩ classY φ.n φ.m = (liveY S).image Vtx.y := by
    ext x; cases x <;> simp [classY, liveY]
  rw [kCount, this, Finset.card_image_of_injective _ (fun _ _ h => Vtx.y.inj h)]

theorem core_partition {φ : PosCNF} (S : Finset (Vertex φ)) (Q : Finset (Fin φ.m))
    (hs : Vtx.s ∉ S)
    (hQ : ∀ j ∈ Q, Vtx.b j ∈ S ∧ Vtx.a j ∈ S)
    (hv : ∀ i, Vtx.v i ∈ S → Vtx.ti i ∈ S)
    (ho : ∀ j, Vtx.b j ∈ S → j ∉ Q →
      Vtx.a j ∉ S ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    Partition (Gphi φ) (core S) (coreB Q) (coreV S) (coreI S Q) := by
  constructor
  · ext x
    simp only [core, coreB, coreV, coreI, liveV, Finset.mem_union,
      Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    cases x <;> simp [isTail, coreSel, hs]
    case b j =>
      by_cases hj : j ∈ Q
      · simp [hj, (hQ j hj).1]
      · simp [hj]
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    simp [coreV] at hx'
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    simp [coreI, coreSel, hj] at hx'
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simp [coreI, coreSel] at hx'
  · intro x hx w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    simp [adj_b]
  · intro x hx w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    simp [gphi_adj, vertexEdge]
  · intro x hx w hw he
    simp only [coreI, Finset.mem_filter] at hx hw
    clear hQ hv hs
    cases x <;> simp [coreSel] at hx
    all_goals cases w <;> simp [coreSel] at hw
    all_goals simp [gphi_adj, vertexEdge] at he
    all_goals first
      | exact (ho _ hx.1 hx.2).2 _ he hw
      | exact (ho _ hw.1 hw.2).2 _ he hx
      | exact (ho _ hx.1 hx.2).1 (he ▸ hw.1)
      | exact (ho _ hw.1 hw.2).1 (he ▸ hx.1)
      | (subst he; exact (ho _ hx.1 hx.2).1 hw.1)
      | (subst he; exact (ho _ hw.1 hw.2).1 hx.1)
      | (subst he; exact (ho _ hw.1 hw.2).1 hx)
      | (subst he; exact (ho _ hx.1 hx.2).1 hw)
  · intro x hx w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    simp [adj_b]
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨.a j, ?_, ?_, ?_⟩
      · simp [coreI, coreSel, (hQ j hj).2]
      · exact ((adj_a j (.b j)).mpr (Or.inr rfl)).symm
      · intro w hw he
        rcases (adj_a j w).mp he with rfl | h
        · exact False.elim (hs (Finset.mem_filter.mp hw).1)
        · exact h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiS : Vtx.v i ∈ S := (Finset.mem_filter.mp hi).2
      refine ⟨.ti i, ?_, ?_, ?_⟩
      · simp [coreI, coreSel, hv i hiS]
      · exact ((adj_vt i (.v i)).mpr rfl).symm
      · intro w _ he
        exact (adj_vt i w).mp he

theorem core_value {φ : PosCNF} (S : Finset (Vertex φ)) (Q : Finset (Fin φ.m))
    (hs : Vtx.s ∉ S)
    (hQ : ∀ j ∈ Q, Vtx.b j ∈ S ∧ Vtx.a j ∈ S)
    (hv : ∀ i, Vtx.v i ∈ S → Vtx.ti i ∈ S)
    (ho : ∀ j, Vtx.b j ∈ S → j ∉ Q →
      Vtx.a j ∉ S ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    sg (Gphi φ) (core S) = g Q.card (liveV S).card := by
  have h := value_eq (Gphi φ) _ _ _ _ (core_partition S Q hs hQ hv ho)
  simpa only [coreB, coreV,
    Finset.card_image_of_injective Q (fun _ _ h => Vtx.b.inj h),
    Finset.card_image_of_injective (liveV S) (fun _ _ h => Vtx.v.inj h)] using h

theorem tail_value_of_protected {φ : PosCNF} (S : Finset (Vertex φ))
    (hp : ∀ i, Vtx.y i ∈ S → Vtx.z i ∈ S) :
    sg (Gphi φ) (tail S) = (liveY S).card % 2 := by
  have hpart : Partition (Gphi φ) (tail S)
      ((liveY S).image Vtx.y) ∅ ((liveZ S).image Vtx.z) := by
    constructor
    · ext x
      simp only [tail, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      cases x <;> simp [isTail, liveY, liveZ]
    · simp
    · apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      simp at hx'
    · simp
    · intro x hx w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      simp [adj_y]
    · simp
    · intro x hx w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      simp [adj_z]
    · simp
    · intro x hx
      simp only [Finset.union_empty] at hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hiS : Vtx.y i ∈ S := (Finset.mem_filter.mp hi).2
      refine ⟨.z i, ?_, (adj_y i (.z i)).mpr (Or.inr rfl), ?_⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp i hiS⟩)
      · intro w _ he
        exact (adj_z i w).mp he
  have h := value_eq (Gphi φ) _ _ _ _ hpart
  simpa [g, Finset.card_image_of_injective (liveY S) (fun _ _ h => Vtx.y.inj h)] using h

theorem core_tail_union {φ : PosCNF} (S : Finset (Vertex φ)) : core S ∪ tail S = S := by
  ext x
  simp only [core, tail, Finset.mem_union, Finset.mem_filter]
  cases isTail x <;> simp

theorem split_value {φ : PosCNF} (S : Finset (Vertex φ)) (hs : Vtx.s ∉ S) :
    sg (Gphi φ) S = (sg (Gphi φ) (core S)) ^^^ (sg (Gphi φ) (tail S)) := by
  conv_lhs => rw [← core_tail_union S]
  apply disjoint_union
  · apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx').2
    rw [h1] at h2; exact Bool.false_ne_true h2
  · intro x hx w hw he
    simp only [core, tail, Finset.mem_filter] at hx hw
    cases x <;> cases w <;> simp_all [isTail, gphi_adj, vertexEdge]

structure Protected {φ : PosCNF} (S : Finset (Vertex φ)) : Prop where
  clause : ∀ j, Vtx.b j ∈ S → Vtx.a j ∈ S
  varLeaf : ∀ i, Vtx.v i ∈ S → Vtx.ti i ∈ S
  pass : ∀ i, Vtx.y i ∈ S → Vtx.z i ∈ S

theorem regular_protected {φ : PosCNF} (S : Finset (Vertex φ)) (h : RegularInvariant S) :
    Protected S := ⟨fun j _ => h.a_mem j, h.vt_mem, fun i => (h.yz_mem i).mp⟩

theorem protects_remove {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (u w : Vertex φ)
    (ha : ∀ j, Vtx.a j = u ∨ Vtx.a j = w → Vtx.b j = u ∨ Vtx.b j = w)
    (ht : ∀ i, Vtx.ti i = u ∨ Vtx.ti i = w → Vtx.v i = u ∨ Vtx.v i = w)
    (hz : ∀ i, Vtx.z i = u ∨ Vtx.z i = w → Vtx.y i = u ∨ Vtx.y i = w) :
    Protected (remove S u w) := by
  have keep {J : Type} (node leaf : J → Vertex φ)
      (hkeep : ∀ i, node i ∈ S → leaf i ∈ S)
      (hdel : ∀ i, leaf i = u ∨ leaf i = w → node i = u ∨ node i = w) :
      ∀ i, node i ∈ remove S u w → leaf i ∈ remove S u w := by
    intro i hi
    obtain ⟨hiw, hiu, hiS⟩ := (remove_mem S u w _).mp hi
    apply (remove_mem S u w _).mpr
    refine ⟨?_, ?_, hkeep i hiS⟩
    · intro he
      rcases hdel i (Or.inr he) with he' | he'
      · exact hiu he'
      · exact hiw he'
    · intro he
      rcases hdel i (Or.inl he) with he' | he'
      · exact hiu he'
      · exact hiw he'
  exact ⟨keep Vtx.b Vtx.a h.clause ha, keep Vtx.v Vtx.ti h.varLeaf ht,
    keep Vtx.y Vtx.z h.pass hz⟩

theorem protected_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (hs : Vtx.s ∉ S) :
    sg (Gphi φ) S = (g (liveB S).card (liveV S).card) ^^^ ((liveY S).card % 2) := by
  have hQ : ∀ j ∈ liveB S, Vtx.b j ∈ S ∧ Vtx.a j ∈ S := by
    intro j hj
    have hb := (Finset.mem_filter.mp hj).2
    exact ⟨hb, h.clause j hb⟩
  have ho : ∀ j, Vtx.b j ∈ S → j ∉ liveB S →
      Vtx.a j ∉ S ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S := by
    intro j hj hn
    exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  rw [split_value S hs, core_value S (liveB S) hs hQ h.varLeaf ho,
    tail_value_of_protected S h.pass]

theorem central_t_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S) :
    sg (Gphi φ) (remove S .s .t) =
      (g (liveB S).card (liveV S).card) ^^^ ((liveY S).card % 2) := by
  have hp : Protected (remove S .s .t) := by
    apply protects_remove S h <;> simp
  have hs : Vtx.s ∉ remove S .s .t := by simp
  have hb : liveB (remove S .s .t) = liveB S := by ext j; simp [liveB]
  have hv : liveV (remove S .s .t) = liveV S := by ext j; simp [liveV]
  have hy : liveY (remove S .s .t) = liveY S := by ext j; simp [liveY]
  rw [protected_value _ hp hs, hb, hv, hy]

theorem central_y_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (i : Fin (Kc φ.n)) :
    sg (Gphi φ) (remove S .s (.y i)) =
      (g (liveB S).card (liveV S).card) ^^^ (((liveY S).erase i).card % 2) := by
  have hp : Protected (remove S .s (.y i)) := by
    apply protects_remove S h <;> simp
  have hs : Vtx.s ∉ remove S .s (.y i) := by simp
  have hb : liveB (remove S .s (.y i)) = liveB S := by ext j; simp [liveB]
  have hv : liveV (remove S .s (.y i)) = liveV S := by ext j; simp [liveV]
  have hy : liveY (remove S .s (.y i)) = (liveY S).erase i := by
    ext j; simp [liveY] <;> tauto
  rw [protected_value _ hp hs, hb, hv, hy]

theorem parity_xor (r k : ℕ) : (r % 2) ^^^ (k % 2) = (r + k) % 2 := by
  rw [Nat.add_mod]
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hr with hr | hr <;> rcases hk with hk | hk <;> rw [hr, hk] <;> decide

theorem exceptional_value {φ : PosCNF} (A : Finset (Vertex φ)) (hA : RegularInvariant A)
    (j : Fin φ.m) (hj : ∀ i ∈ φ.clause j, Vtx.f i ∉ A)
    (hm : φ.m % 2 = 1) (hr : φ.m ≤ (liveV A).card) :
    sg (Gphi φ) (remove A .s (.a j)) = ((liveV A).card + (liveY A).card) % 2 := by
  let D := remove A Vtx.s (Vtx.a j)
  let Q : Finset (Fin φ.m) := Finset.univ.erase j
  have hs : Vtx.s ∉ D := by simp [D]
  have hQ : ∀ q ∈ Q, Vtx.b q ∈ D ∧ Vtx.a q ∈ D := by
    intro q hq
    have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
    simp [D, hA.b_mem q, hA.a_mem q, hqj]
  have hv : ∀ i, Vtx.v i ∈ D → Vtx.ti i ∈ D := by
    intro i hi
    have hiA := remove_subset A Vtx.s (Vtx.a j) hi
    simp [D, hA.vt_mem i hiA]
  have ho : ∀ q, Vtx.b q ∈ D → q ∉ Q →
      Vtx.a q ∉ D ∧ ∀ i ∈ φ.clause q, Vtx.f i ∉ D := by
    intro q _ hq
    have hqj : q = j := by simpa [Q] using hq
    subst q
    constructor
    · simp [D]
    · intro i hi hmem
      exact hj i hi (remove_subset A Vtx.s (Vtx.a j) hmem)
  have hp : ∀ i, Vtx.y i ∈ D → Vtx.z i ∈ D := by
    intro i hi
    have hiA := remove_subset A Vtx.s (Vtx.a j) hi
    simp [D, (hA.yz_mem i).mp hiA]
  have hvset : liveV D = liveV A := by ext i; simp [liveV, D]
  have hyset : liveY D = liveY A := by ext i; simp [liveY, D]
  have hc := core_value D Q hs hQ hv ho
  have ht := tail_value_of_protected D hp
  have hqc : Q.card = φ.m - 1 := by simp [Q]
  have hg : g (φ.m - 1) (liveV A).card = (liveV A).card % 2 := by
    unfold g
    omega
  change sg (Gphi φ) D = _
  rw [split_value D hs, hc, ht, hqc, hvset, hyset, hg, parity_xor]

theorem high_xor_nonzero (a k : ℕ) (ha : a = 2 ∨ a = 3) : a ^^^ (k % 2) ≠ 0 := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hk with hk | hk <;> rw [hk] <;> decide

theorem central_t_winning {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (hmin : min (liveB S).card (liveV S).card % 2 = 1) :
    FirstPlayerWins (Gphi φ) (remove S .s .t) := by
  apply winning_of_value_ne_zero
  rw [central_t_value S h]
  apply high_xor_nonzero
  unfold g
  omega

theorem central_y_winning {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (i : Fin (Kc φ.n))
    (hmin : min (liveB S).card (liveV S).card % 2 = 1) :
    FirstPlayerWins (Gphi φ) (remove S .s (.y i)) := by
  apply winning_of_value_ne_zero
  rw [central_y_value S h i]
  apply high_xor_nonzero
  unfold g
  omega

theorem central_reply_wins {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (hs : Vtx.s ∈ S) (ht : Vtx.t ∈ S) (hk : 0 < (liveY S).card)
    (hmin : min (liveB S).card (liveV S).card % 2 = 0) :
    FirstPlayerWins (Gphi φ) S := by
  have hg : g (liveB S).card (liveV S).card =
      ((liveB S).card + (liveV S).card) % 2 := by simp [g, hmin]
  by_cases hz : ((liveB S).card + (liveV S).card + (liveY S).card) % 2 = 0
  · apply winning_of_zero_reply (Gphi φ) S .s .t hs ht
      ((adj_s (.t : Vertex φ)).mpr (Or.inl rfl))
    rw [central_t_value S h, hg, parity_xor]
    exact hz
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp hk
    have hiS : Vtx.y i ∈ S := (Finset.mem_filter.mp hi).2
    apply winning_of_zero_reply (Gphi φ) S .s (.y i) hs hiS
      ((adj_s (.y i)).mpr (Or.inr (Or.inr ⟨i, rfl⟩)))
    rw [central_y_value S h i, Finset.card_erase_of_mem hi, hg, parity_xor]
    omega

theorem liveV_remove_b_lower {φ : PosCNF} (S : Finset (Vertex φ))
    (j : Fin φ.m) (x : Vertex φ) :
    (liveV S).card - 1 ≤ (liveV (remove S (.b j) x)).card := by
  have hcases : liveV (remove S (.b j) x) = liveV S ∨
      ∃ i, liveV (remove S (.b j) x) = (liveV S).erase i := by
    cases x
    case v i =>
      right
      refine ⟨i, ?_⟩
      ext q; simp [liveV] <;> tauto
    all_goals left; ext i; simp [liveV]
  rcases hcases with h | ⟨i, h⟩
  · rw [h]; omega
  · rw [h]; exact Finset.pred_card_le_card_erase

theorem protected_remove_b {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (j : Fin φ.m) (x : Vertex φ) (he : (Gphi φ).Adj (.b j) x) :
    Protected (remove S (.b j) x) := by
  rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩
  all_goals apply protects_remove S h <;> simp

theorem clause_deviation_winning {φ : PosCNF} (S : Finset (Vertex φ))
    (h : RegularInvariant S) (hm : φ.m % 2 = 1)
    (hr : φ.m ≤ (liveV S).card) (hk : 0 < (liveY S).card)
    (j : Fin φ.m) (x : Vertex φ) (he : (Gphi φ).Adj (.b j) x) :
    FirstPlayerWins (Gphi φ) (remove S (.b j) x) := by
  have hp := protected_remove_b S (regular_protected S h) j x he
  have hlow := liveV_remove_b_lower S j x
  have hs : Vtx.s ∈ remove S (.b j) x := by
    rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩ <;>
      simpa using h.s_mem
  have ht : Vtx.t ∈ remove S (.b j) x := by
    rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩ <;>
      simpa using h.t_mem
  have hb : liveB (remove S (.b j) x) = Finset.univ.erase j := by
    rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩ <;>
      (ext q; simp [liveB, h.b_mem])
  have hy : liveY (remove S (.b j) x) = liveY S := by
    rcases (adj_b j x).mp he with rfl | ⟨i, rfl⟩ | ⟨i, _, rfl⟩ <;>
      (ext q; simp [liveY])
  apply central_reply_wins _ hp hs ht
  · rwa [hy]
  · rw [hb]
    have hcard : (Finset.univ.erase j).card = φ.m - 1 := by simp
    rw [hcard]
    omega

theorem remove_remove_comm {φ : PosCNF} (S : Finset (Vertex φ)) (a b c d : Vertex φ) :
    remove (remove S a b) c d = remove (remove S b c) a d := by
  ext x; simp only [remove_mem] <;> tauto

theorem clause_reply_f_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (j : Fin φ.m) (i : Fin φ.n) :
    sg (Gphi φ) (remove (remove S .s (.a j)) (.b j) (.f i)) =
      (g ((liveB S).erase j).card (liveV S).card) ^^^ ((liveY S).card % 2) := by
  let D := remove (remove S Vtx.s (Vtx.a j)) (Vtx.b j) (Vtx.f i)
  have horder : D = remove (remove S (.a j) (.b j)) .s (.f i) := remove_remove_comm _ _ _ _ _
  have hp : Protected D := by
    rw [horder]
    have hbase : Protected (remove S (.a j) (.b j)) := by
      apply protects_remove S h <;> simp
    apply protects_remove _ hbase <;> simp
  have hs : Vtx.s ∉ D := by simp [D]
  have hb : liveB D = (liveB S).erase j := by ext q; simp [liveB, D] <;> tauto
  have hv : liveV D = liveV S := by ext q; simp [liveV, D]
  have hy : liveY D = liveY S := by ext q; simp [liveY, D]
  change sg (Gphi φ) D = _
  rw [protected_value _ hp hs, hb, hv, hy]

theorem clause_reply_v_value {φ : PosCNF} (S : Finset (Vertex φ)) (h : Protected S)
    (j : Fin φ.m) (i : Fin (Rc φ.n φ.m)) :
    sg (Gphi φ) (remove (remove S .s (.a j)) (.b j) (.v i)) =
      (g ((liveB S).erase j).card ((liveV S).erase i).card) ^^^ ((liveY S).card % 2) := by
  let D := remove (remove S Vtx.s (Vtx.a j)) (Vtx.b j) (Vtx.v i)
  have horder : D = remove (remove S (.a j) (.b j)) .s (.v i) := remove_remove_comm _ _ _ _ _
  have hp : Protected D := by
    rw [horder]
    have hbase : Protected (remove S (.a j) (.b j)) := by
      apply protects_remove S h <;> simp
    apply protects_remove _ hbase <;> simp
  have hs : Vtx.s ∉ D := by simp [D]
  have hb : liveB D = (liveB S).erase j := by ext q; simp [liveB, D] <;> tauto
  have hv : liveV D = (liveV S).erase i := by ext q; simp [liveV, D] <;> tauto
  have hy : liveY D = liveY S := by ext q; simp [liveY, D]
  change sg (Gphi φ) D = _
  rw [protected_value _ hp hs, hb, hv, hy]

theorem liveB_regular {φ : PosCNF} (S : Finset (Vertex φ)) (h : RegularInvariant S) :
    liveB S = Finset.univ := by ext j; simp [liveB, h.b_mem]

theorem clause_escape_winning {φ : PosCNF} (S : Finset (Vertex φ)) (h : RegularInvariant S)
    (hm : φ.m % 2 = 1) (hr : φ.m ≤ (liveV S).card)
    (j : Fin φ.m) (i : Fin φ.n) (hi : i ∈ φ.clause j)
    (hiS : Vtx.f i ∈ S) :
    FirstPlayerWins (Gphi φ) (remove S .s (.a j)) := by
  have hp := regular_protected S h
  have hbcard : ((liveB S).erase j).card = φ.m - 1 := by
    rw [liveB_regular S h]
    simp
  have hbr : g (φ.m - 1) (liveV S).card = (liveV S).card % 2 := by
    unfold g; omega
  have hbr' : g (φ.m - 1) ((liveV S).card - 1) =
      ((liveV S).card - 1) % 2 := by unfold g; omega
  have hjD : Vtx.b j ∈ remove S .s (.a j) := by simp [h.b_mem]
  by_cases hz : ((liveV S).card + (liveY S).card) % 2 = 0
  · have hiD : Vtx.f i ∈ remove S .s (.a j) := by simp [hiS]
    apply winning_of_zero_reply (Gphi φ) _ (.b j) (.f i) hjD hiD
      ((adj_b j (.f i)).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
    rw [clause_reply_f_value S hp j i, hbcard, hbr, parity_xor]
    exact hz
  · have hvpos : 0 < (liveV S).card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hvpos
    have hvS : Vtx.v v ∈ S := (Finset.mem_filter.mp hv).2
    have hvD : Vtx.v v ∈ remove S .s (.a j) := by simp [hvS]
    apply winning_of_zero_reply (Gphi φ) _ (.b j) (.v v) hjD hvD
      ((adj_b j (.v v)).mpr (Or.inr (Or.inl ⟨v, rfl⟩)))
    rw [clause_reply_v_value S hp j v, hbcard, Finset.card_erase_of_mem hv, hbr', parity_xor]
    omega

def vertexExceptional {φ : PosCNF} (S : Finset (Vertex φ)) (u w : Vertex φ) : Prop :=
  ∃ j, sameVertexEdge u w .s (.a j) ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S

theorem sameVertexEdge_swap {φ : PosCNF} (u w x y : Vertex φ) :
    sameVertexEdge u w x y ↔ sameVertexEdge w u x y := by
  unfold sameVertexEdge
  tauto

theorem vertexRegular_swap {φ : PosCNF} (u w : Vertex φ) :
    vertexRegular u w ↔ vertexRegular w u := by
  simp only [vertexRegular, sameVertexEdge_swap u w]

theorem vertexExceptional_swap {φ : PosCNF} (S : Finset (Vertex φ)) (u w : Vertex φ) :
    vertexExceptional S u w ↔ vertexExceptional S w u := by
  simp only [vertexExceptional, sameVertexEdge_swap u w]

theorem vertex_deviation_wins {φ : PosCNF} (S : Finset (Vertex φ)) (h : RegularInvariant S)
    (hm : φ.m % 2 = 1) (hr : φ.m ≤ (liveV S).card)
    (hk : 0 < (liveY S).card) (u w : Vertex φ)
    (he : (Gphi φ).Adj u w) (hn : ¬ vertexRegular u w)
    (hx : ¬ vertexExceptional S u w) : FirstPlayerWins (Gphi φ) (remove S u w) := by
  have hp := regular_protected S h
  have hmin : min (liveB S).card (liveV S).card % 2 = 1 := by
    rw [liveB_regular S h, Finset.card_univ, Fintype.card_fin]
    omega
  have forward (u w : Vertex φ) (he : vertexEdge φ u w)
      (hn : ¬ vertexRegular u w) (hx : ¬ vertexExceptional S u w) :
      FirstPlayerWins (Gphi φ) (remove S u w) := by
    rcases he with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ |
      ⟨j, i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ |
      ⟨j, i, hi, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · exact central_t_winning S hp hmin
    · have hnot : ¬ ∀ i ∈ φ.clause j, Vtx.f i ∉ S := by
        intro hall
        exact hx ⟨j, Or.inl ⟨rfl, rfl⟩, hall⟩
      push Not at hnot
      obtain ⟨i, hi, hiS⟩ := hnot
      exact clause_escape_winning S h hm hr j i hi hiS
    · rw [remove_swap]
      exact clause_deviation_winning S h hm hr hk j (.a j) ((adj_b j (.a j)).mpr (Or.inl rfl))
    · exact clause_deviation_winning S h hm hr hk j (.v i)
        ((adj_b j (.v i)).mpr (Or.inr (Or.inl ⟨i, rfl⟩)))
    · exact False.elim (hn (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩))
    · exact False.elim (hn (Or.inr (Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩)))
    · exact clause_deviation_winning S h hm hr hk j (.f i)
        ((adj_b j (.f i)).mpr (Or.inr (Or.inr ⟨i, hi, rfl⟩)))
    · exact central_y_winning S hp i hmin
    · exact False.elim (hn (Or.inr (Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)))
  rcases ((gphi_adj u w).mp he).2 with he | he
  · exact forward u w he hn hx
  · rw [remove_swap]
    exact forward w u he (fun hh => hn ((vertexRegular_swap w u).mp hh))
      (fun hh => hx ((vertexExceptional_swap S w u).mp hh))

theorem claim7_main (φ : PosCNF) (hm : Odd φ.m) (S : Finset (Vtx φ.n φ.m))
    (hS : ReachableByAP φ S) (hr : φ.m ≤ rCount S) (hk : 1 ≤ kCount S)
    (u w : Vtx φ.n φ.m) (huw : (Gphi φ).Adj u w)
    (hna : ¬ IsAssignMove φ u w) (hnp : ¬ IsPassMove φ u w)
    (hexc : ¬ ∃ j : Fin φ.m, s(u, w) = s(Vtx.s, Vtx.a j) ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    FirstPlayerWins (Gphi φ) (S \ {u, w}) := by
  have hm' : φ.m % 2 = 1 := Nat.odd_iff.mp hm
  rw [rCount_eq] at hr
  rw [kCount_eq] at hk
  apply vertex_deviation_wins S (regular_invariant S hS) hm' hr (by omega) u w huw
  · intro hh
    rcases (regular_iff u w).mp hh with h | h
    · exact hna h
    · exact hnp h
  · rintro ⟨j, hj, hall⟩
    apply hexc
    refine ⟨j, ?_, hall⟩
    rw [Sym2.eq_iff]
    exact hj

theorem claim8_main (φ : PosCNF) (hm : Odd φ.m) (S : Finset (Vtx φ.n φ.m))
    (hS : ReachableByAP φ S) (hr : φ.m ≤ rCount S) (j : Fin φ.m)
    (hj : ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    ¬ FirstPlayerWins (Gphi φ) (S \ {Vtx.s, Vtx.a j}) ↔ Even (rCount S + kCount S) := by
  have hm' : φ.m % 2 = 1 := Nat.odd_iff.mp hm
  rw [rCount_eq] at hr ⊢
  rw [kCount_eq, Nat.even_iff]
  have h := losing_iff_zero (Gphi φ) (remove S .s (.a j))
  rw [exceptional_value S (regular_invariant S hS) j hj hm' hr] at h
  exact h

end ArcKayles192.PSPACE.CombAux

open ArcKayles192.PSPACE

theorem solution (φ : PosCNF) (hm : Odd φ.m) (S : Finset (Vtx φ.n φ.m))
    (hS : ReachableByAP φ S) (hr : φ.m ≤ rCount S) (hk : 1 ≤ kCount S)
    (u w : Vtx φ.n φ.m) (hu : u ∈ S) (hw : w ∈ S) (huw : (Gphi φ).Adj u w)
    (hna : ¬ IsAssignMove φ u w) (hnp : ¬ IsPassMove φ u w)
    (hexc : ¬ ∃ j : Fin φ.m, s(u, w) = s(Vtx.s, Vtx.a j) ∧ ∀ i ∈ φ.clause j, Vtx.f i ∉ S) :
    FirstPlayerWins (Gphi φ) (S \ {u, w}) :=
  CombAux.claim7_main φ hm S hS hr hk u w huw hna hnp hexc
