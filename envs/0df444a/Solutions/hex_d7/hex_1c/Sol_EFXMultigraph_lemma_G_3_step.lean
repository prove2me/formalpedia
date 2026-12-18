-- Prove2me | solution 1 for EFXMultigraph.lemma_G_3_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:10:01.723315+00:00
-- url     : https://prove2.me/submissions/788d7916-2c67-4dfc-ae12-76fb6c3dfc31

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_3c.hex_b1.Thm_EFXMultigraph_observation_2_12
import Theorems.hex_90.hex_56.Thm_EFXMultigraph_lemma_4_3g
import Theorems.hex_99.hex_70.Thm_EFXMultigraph_lemma_4_6g
import Theorems.hex_3e.hex_fb.Thm_EFXMultigraph_reduceTrees_progress_43g

set_option autoImplicit false

open Classical

namespace EFXMultigraph.GB

open EFXMultigraph

section Core

variable {n m : ℕ}

lemma mem_Eij {Γ : Multigraph n m} {i j : Fin n} {g : Fin m} :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by
  simp [Multigraph.Eij]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp only [mem_Eij, Sym2.eq_swap]

lemma mem_E {Γ : Multigraph n m} {i : Fin n} {g : Fin m} : g ∈ Γ.E i ↔ i ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_subset_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left i j

lemma Eij_disj {Γ : Multigraph n m} {i j k : Fin n} (h : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_Eij] at h1 h2; rw [h1] at h2; exact h (Sym2.congr_right.1 h2)

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g; simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (h ▸ Sym2.mk_isDiag_iff.2 rfl)

/-- Goods of `E_{i,j}` lying in `E_y` force `y ∈ {i, j}`. -/
lemma mem_Eij_E {Γ : Multigraph n m} {i j y : Fin n} {g : Fin m} (h1 : g ∈ Γ.Eij i j)
    (h2 : g ∈ Γ.E y) : y = i ∨ y = j := by
  rw [mem_Eij] at h1; rw [mem_E, h1] at h2; exact Sym2.mem_iff.1 h2

lemma holder {Γ : Multigraph n m} {X : Alloc n m} (hO : IsOrientation Γ X) {i j y : Fin n}
    {g : Fin m} (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ X y) : y = i ∨ y = j :=
  mem_Eij_E h1 (hO.2 y h2)

lemma mem_allocated {X : Alloc n m} {g : Fin m} : g ∈ allocated X ↔ ∃ y, g ∈ X y := by
  simp [allocated]

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left
lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right
lemma b_eq (i j : Fin n) : U.b i j = I.graph.Eij i j \ U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_left, (U.disjoint i j).symm.sdiff_eq_left]
lemma a_eq (i j : Fin n) : U.a i j = I.graph.Eij i j \ U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_right, (U.disjoint i j).sdiff_eq_left]

lemma mono {i : Fin n} {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T := I.mono i S T h

lemma resents_iff {X : Alloc n m} {u w : Fin n} :
    Resents U X u w ↔ u ≠ w ∧ I.v u (X u) < I.v u (U.a u w) := Iff.rfl

/-- A height-one allocation stays height-one when resentment only shrinks and resented agents keep
their bundles. -/
lemma heightOne_of_sub {X Y : Alloc n m} (hX : IsHeightOne U X) (hO : IsOrientation I.graph Y)
    (hU : IsUnitary U Y) (hsub : ∀ u w, Resents U Y u w → Resents U X u w)
    (hfix : ∀ u w, Resents U Y u w → Y w = X w) : IsHeightOne U Y := by
  obtain ⟨⟨_, _, ⟨hac, h2⟩, h4⟩, hh⟩ := hX
  refine ⟨⟨hO, hU, ⟨hac.anti ?_, fun u w h h' => h2 u w (hsub u w h) (hsub w u h')⟩,
    fun i j h => (hfix i j h).trans (h4 i j (hsub i j h))⟩,
    fun u w z h h' => hh u w z (hsub u w h) (hsub w z h')⟩
  intro u w; simp only [SimpleGraph.fromRel_adj]
  rintro ⟨hne, h | h⟩
  · exact ⟨hne, Or.inl (hsub _ _ h)⟩
  · exact ⟨hne, Or.inr (hsub _ _ h)⟩

end Core

end EFXMultigraph.GB
namespace EFXMultigraph.GB

open EFXMultigraph

section Gen

variable {n m : ℕ}

lemma acyc_of_rank {R : Fin n → Fin n → Prop} (f : Fin n → ℕ) (hf : ∀ u w, R u w → f w < f u)
    (hin : ∀ w u u', R u w → R u' w → u = u') : (SimpleGraph.fromRel R).IsAcyclic := by
  intro v c hc
  obtain ⟨x, hx, hmin⟩ := c.support.toFinset.exists_min_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hx
  have hc' : (c.rotate x hx).IsCycle := hc.rotate hx
  set d := c.rotate x hx
  have hmin' : ∀ y ∈ d.support, f x ≤ f y := by
    intro y hy
    exact hmin y (List.mem_toFinset.2 ((c.mem_support_rotate_iff x hx).1 hy))
  have hnn := hc'.not_nil
  have hy := SimpleGraph.Walk.adj_snd hnn
  have hz := SimpleGraph.Walk.adj_penultimate hnn
  have hne := hc'.snd_ne_penultimate
  have hfy := hmin' _ (d.getVert_mem_support 1)
  have hfz := hmin' _ (d.getVert_mem_support (d.length - 1))
  rw [SimpleGraph.fromRel_adj] at hy hz
  have ry : R d.snd x := by
    rcases hy.2 with h | h
    · exact absurd (hf _ _ h) (not_lt.2 hfy)
    · exact h
  have rz : R d.penultimate x := by
    rcases hz.2 with h | h
    · exact h
    · exact absurd (hf _ _ h) (not_lt.2 hfz)
  exact hne (hin x _ _ ry rz)

/-- Goods of `E_{k,l}` are not incident to an agent `i ∉ {k, l}`. -/
lemma Eij_E_disj {Γ : Multigraph n m} {i k l : Fin n} (hk : i ≠ k) (hl : i ≠ l) :
    Disjoint (Γ.Eij k l) (Γ.E i) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rcases mem_Eij_E h1 h2 with h | h
  · exact hk h
  · exact hl h

lemma Eij_disj2 {Γ : Multigraph n m} {i j k l : Fin n} (hk : i ≠ k) (hl : i ≠ l) :
    Disjoint (Γ.Eij i j) (Γ.Eij k l) :=
  Finset.disjoint_of_subset_left (Eij_subset_E Γ i j) (Eij_E_disj hk hl).symm

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma v_empty_le (x : Fin n) (S : Finset (Fin m)) : I.v x ∅ ≤ I.v x S :=
  mono (Finset.empty_subset _)

lemma v_of_disj {x : Fin n} {C : Finset (Fin m)} (h : Disjoint C (I.graph.E x)) :
    I.v x C = I.v x ∅ := by
  rw [I.supported x C, Finset.disjoint_iff_inter_eq_empty.1 h]

lemma Bset_sub (t : Fin n) : Bset U t ⊆ I.graph.E t := by
  intro g hg
  simp only [Bset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  obtain ⟨k, -, hk⟩ := hg
  have h1 : g ∈ I.graph.Eij t k := by rw [Eij_comm]; exact b_sub U k t hk
  exact Eij_subset_E _ _ _ h1

lemma Bset_inter {t k : Fin n} (hk : k ≠ t) : Bset U t ∩ I.graph.Eij t k = U.b k t := by
  ext g
  simp only [Bset, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨k', -, hg⟩, hE⟩
    have : k' = k := by
      by_contra hne
      have h1 : g ∈ I.graph.Eij t k' := by rw [Eij_comm]; exact b_sub U k' t hg
      exact Finset.disjoint_left.1 (Eij_disj hne) h1 hE
    subst this; exact hg
  · intro hg
    exact ⟨⟨k, hk, hg⟩, by rw [Eij_comm]; exact b_sub U k t hg⟩

/-- The four shapes of a unit bundle seen from agent `x`. -/
lemma unit_cases {C : Finset (Fin m)} (hC : U.IsUnit C) (x : Fin n) :
    Disjoint C (I.graph.E x) ∨
      ∃ k, k ≠ x ∧ (C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) := by
  obtain ⟨i, j, hij, hC⟩ := hC
  by_cases hx : x = i
  · subst hx; right; exact ⟨j, hij.symm, by rcases hC with h | h <;> simp [h]⟩
  by_cases hy : x = j
  · subst hy; right; exact ⟨i, hij, by rcases hC with h | h <;> simp [h]⟩
  left
  rcases hC with h | h <;> rw [h]
  · exact Finset.disjoint_of_subset_left (a_sub U i j) (Eij_E_disj hx hy)
  · exact Finset.disjoint_of_subset_left (b_sub U i j) (Eij_E_disj hx hy)

lemma unit_sub {x k : Fin n} {C : Finset (Fin m)}
    (h : C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) : C ⊆ I.graph.Eij x k := by
  rcases h with h | h | h | h <;> rw [h]
  · exact a_sub U x k
  · exact b_sub U x k
  · rw [Eij_comm]; exact a_sub U k x
  · rw [Eij_comm]; exact b_sub U k x

lemma unit_le_a {x k : Fin n} {C : Finset (Fin m)}
    (h : C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) :
    I.v x C ≤ I.v x (U.a x k) := by
  rcases h with h | h | h | h <;> subst h
  · exact le_refl (I.v x (U.a x k))
  · exact U.a_ge_b x k
  · exact (le_max_left (I.v x (U.a k x)) (I.v x (U.b k x))).trans (U.balanced x k).1
  · exact (le_max_right (I.v x (U.a k x)) (I.v x (U.b k x))).trans (U.balanced x k).1

/-- Second half of unitarity, agent by agent and pair by pair. -/
lemma unitary2_of {Y : Alloc n m} {x : Fin n}
    (h : ∀ k, k ≠ x → I.v x (U.a x k) ≤ I.v x (Y x) ∨
      ∀ C : Finset (Fin m), C ⊆ I.graph.Eij x k → Disjoint C (allocated Y) →
        (C = U.a x k ∨ C = U.b x k ∨ C = U.a k x ∨ C = U.b k x) → I.v x C ≤ I.v x (Y x)) :
    ∀ C, U.IsUnit C → Disjoint C (allocated Y) → I.v x C ≤ I.v x (Y x) := by
  intro C hC hd
  rcases unit_cases U hC x with h0 | ⟨k, hk, hCk⟩
  · rw [v_of_disj h0]; exact v_empty_le _ _
  rcases h k hk with h1 | h1
  · exact (unit_le_a U hCk).trans h1
  · exact h1 C (unit_sub U hCk) hd hCk

/-- Freeness transfers between two orientations agreeing (up to inclusion) on `E_{x,k}`. -/
lemma free_transfer {X Y : Alloc n m} (hOX : IsOrientation I.graph X) {x k : Fin n}
    {C : Finset (Fin m)} (hC : C ⊆ I.graph.Eij x k) (h1 : X x ∩ I.graph.Eij x k ⊆ Y x)
    (h2 : X k ∩ I.graph.Eij x k ⊆ Y k) (hfree : Disjoint C (allocated Y)) :
    Disjoint C (allocated X) := by
  rw [Finset.disjoint_left]; intro g hgC hg
  rw [mem_allocated] at hg; obtain ⟨y, hy⟩ := hg
  have hE := hC hgC
  apply Finset.disjoint_left.1 hfree hgC
  rw [mem_allocated]
  rcases holder hOX hE hy with rfl | rfl
  · exact ⟨y, h1 (Finset.mem_inter.2 ⟨hy, hE⟩)⟩
  · exact ⟨y, h2 (Finset.mem_inter.2 ⟨hy, hE⟩)⟩

/-- In a unitary orientation nobody resents an agent holding an empty `a`-bundle from them. -/
lemma no_resent_empty {X : Alloc n m} (hO : IsOrientation I.graph X) (hU : IsUnitary U X)
    {x y : Fin n} (hy : X y = U.a y x) (ha : U.a y x = ∅) : ¬ Resents U X x y := by
  rintro ⟨hne, hlt⟩
  have hb : U.b y x = I.graph.Eij y x := by rw [b_eq, ha, Finset.sdiff_empty]
  rcases (hU x).1 y hne.symm with h | h | h <;> unfold Holds at h
  · exact absurd (mono (h ▸ Finset.inter_subset_left)) (not_le.2 hlt)
  · refine absurd (mono ?_) (not_le.2 hlt)
    intro g hg
    have hgE : g ∈ I.graph.Eij x y := a_sub U x y hg
    have : g ∈ U.b y x := by rw [hb, Eij_comm]; exact hgE
    rw [← h] at this; exact (Finset.mem_inter.1 this).1
  · refine absurd ((hU x).2 (U.a x y) ⟨x, y, hne, Or.inl rfl⟩ ?_) (not_le.2 hlt)
    rw [Finset.disjoint_left]; intro g hg hgA
    rw [mem_allocated] at hgA; obtain ⟨z, hz⟩ := hgA
    have hgE := a_sub U x y hg
    rcases holder hO hgE hz with rfl | rfl
    · have : g ∈ X z ∩ I.graph.Eij z y := Finset.mem_inter.2 ⟨hz, hgE⟩
      rw [h] at this; simp at this
    · rw [hy, ha] at hz; simp at hz

/-- Two `a`-bundles of the same agent toward different agents can only coincide when empty. -/
lemma a_eq_empty {x y z : Fin n} (hyz : y ≠ z) (h : U.a x y = U.a x z) : U.a x y = ∅ := by
  have h1 := a_sub U x y
  have h2 : U.a x y ⊆ I.graph.Eij x z := h ▸ a_sub U x z
  exact Finset.subset_empty.1 (fun g hg =>
    absurd (h2 hg) (Finset.disjoint_left.1 (Eij_disj hyz) (h1 hg)))

/-- A single unit bundle satisfies the first half of unitarity. -/
lemma holds_single {Y : Alloc n m} {x k0 : Fin n} (hk0 : k0 ≠ x)
    (h : Y x = U.a x k0 ∨ Y x = U.b k0 x) :
    ∀ k, k ≠ x → Holds I.graph Y x k (U.a x k) ∨ Holds I.graph Y x k (U.b k x) ∨
      Holds I.graph Y x k ∅ := by
  have hsub : Y x ⊆ I.graph.Eij x k0 := by
    rcases h with h | h <;> rw [h]
    · exact a_sub U x k0
    · rw [Eij_comm]; exact b_sub U k0 x
  intro k hk; unfold Holds
  by_cases hkk : k = k0
  · subst hkk; rw [Finset.inter_eq_left.2 hsub]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    exact Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left hsub (Eij_disj (Ne.symm hkk)))

lemma single_sub {Y : Alloc n m} {x k0 : Fin n} (h : Y x = U.a x k0 ∨ Y x = U.b k0 x) :
    Y x ⊆ I.graph.Eij x k0 := by
  rcases h with h | h <;> rw [h]
  · exact a_sub U x k0
  · rw [Eij_comm]; exact b_sub U k0 x

end Gen

end EFXMultigraph.GB

namespace EFXMultigraph.GB

open EFXMultigraph

section Pw

variable {n m : ℕ}

lemma inter_E_eq (Γ : Multigraph n m) (i : Fin n) (S : Finset (Fin m)) :
    S ∩ Γ.E i = Finset.univ.biUnion (fun j => S ∩ Γ.Eij i j) := by
  ext g
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_E, mem_Eij]
  constructor
  · rintro ⟨hS, hi⟩
    obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.mp hi
    exact ⟨j, hS, hj⟩
  · rintro ⟨j, hS, hj⟩
    exact ⟨hS, by rw [hj]; exact Sym2.mem_mk_left _ _⟩

/-- Piecewise comparison over the edge classes `E_{i,j}` (iterated Observation 2.1). -/
lemma pw (I : MultigraphInstance n m) (i : Fin n) (hi : IsCancelable (I.v i))
    (S T : Finset (Fin m))
    (h : ∀ j, I.v i (S ∩ I.graph.Eij i j) ≤ I.v i (T ∩ I.graph.Eij i j)) :
    I.v i S ≤ I.v i T := by
  rw [I.supported i S, I.supported i T, inter_E_eq, inter_E_eq]
  have key : ∀ J : Finset (Fin n), I.v i (J.biUnion fun j => S ∩ I.graph.Eij i j) ≤
      I.v i (J.biUnion fun j => T ∩ I.graph.Eij i j) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J hj ih =>
      rw [Finset.biUnion_insert, Finset.biUnion_insert]
      refine observation_2_1 I.toFairDivisionInstance i hi _ _ _ _ (h j) ih ?_
      rw [Finset.disjoint_left]
      intro g hg hg'
      have hgE : g ∈ I.graph.Eij i j := by
        rcases Finset.mem_union.mp hg with h | h <;> exact (Finset.mem_inter.mp h).2
      obtain ⟨j', hj', hg2⟩ : ∃ j' ∈ J, g ∈ I.graph.Eij i j' := by
        simp only [Finset.mem_union, Finset.mem_biUnion] at hg'
        rcases hg' with ⟨j', h1, h2⟩ | ⟨j', h1, h2⟩ <;> exact ⟨j', h1, (Finset.mem_inter.mp h2).2⟩
      have hne : j ≠ j' := fun e => hj (e ▸ hj')
      exact Finset.disjoint_left.mp (Eij_disj hne) hgE hg2
  exact key _

variable {I : MultigraphInstance n m}

lemma Aset_inter (U : UnitBundles I) (X : Alloc n m) (r j : Fin n) (hj : j ≠ r) :
    Aset U X r ∩ I.graph.Eij r j =
      if X r ∩ I.graph.Eij r j = ∅ then
        (if X j ∩ I.graph.Eij r j = ∅ then U.a r j else I.graph.Eij r j \ X j) else ∅ := by
  ext g
  constructor
  · intro hg
    obtain ⟨hA, hE⟩ := Finset.mem_inter.mp hg
    simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hA
    rcases hA with ⟨j', ⟨-, h1, h2⟩, hga⟩ | ⟨j', ⟨-, h1, h2⟩, hga⟩
    · have hgE' : g ∈ I.graph.Eij r j' := a_sub U r j' hga
      have : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj hne) hgE' hE
      subst this
      simp [h1, h2, hga]
    · have hgE' : g ∈ I.graph.Eij r j' := (Finset.mem_sdiff.mp hga).1
      have : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj hne) hgE' hE
      subst this
      rw [if_pos h1, if_neg (Finset.nonempty_iff_ne_empty.mp h2)]
      exact hga
  · intro hg
    split_ifs at hg with h1 h2
    · refine Finset.mem_inter.mpr ⟨?_, a_sub U r j hg⟩
      simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inl ⟨j, ⟨hj, h1, h2⟩, hg⟩
    · refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_sdiff.mp hg).1⟩
      simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨j, ⟨hj, h1, Finset.nonempty_iff_ne_empty.mpr h2⟩, hg⟩
    · simp at hg

end Pw

end EFXMultigraph.GB

namespace EFXMultigraph.GB

open EFXMultigraph

/-- Preconditions of update F1 with the inequality in the form of main case F
(`a_{k,j} ∪ D_k(X) ≻_k X_k`). -/
def F1PreW {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m)
    (i j k : Fin n) : Prop :=
  IsHeightOne U X ∧ k ≠ j ∧ Resents U X j i ∧ ¬ IsResented U X k ∧
  I.v k (X k) < I.v k (U.a k j ∪ Dset U X k) ∧ ¬ Possesses I.graph X k j (U.a k j) ∧
  (∀ x, x ≠ k → HoldsAtMostOneUnit U X x) ∧ MostResents U X j i

end EFXMultigraph.GB

namespace EFXMultigraph.GB

open EFXMultigraph

section F1a

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

lemma disj_of_E {S T : Finset (Fin m)} {i j y : Fin n} (hS : S ⊆ I.graph.Eij i j)
    (hT : T ⊆ I.graph.E y) (hi : y ≠ i) (hj : y ≠ j) : Disjoint S T := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rcases mem_Eij_E (hS h1) (hT h2) with h | h
  · exact hi h
  · exact hj h

-- Variable names follow S7's U2 file: `t = k`, `p = j`, `q = i` of update F1.
variable {X : Alloc n m} {t p q : Fin n}

lemma pre_ne (hpre : F1PreW U X q p t) : t ≠ p ∧ p ≠ q ∧ q ≠ t :=
  ⟨hpre.2.1, hpre.2.2.1.1, fun h => hpre.2.2.2.1 ⟨p, h ▸ hpre.2.2.1⟩⟩

lemma p_nr (hpre : F1PreW U X q p t) : ¬ IsResented U X p :=
  fun ⟨x, hx⟩ => hpre.1.2 x p q hx hpre.2.2.1

lemma Xq_eq (hpre : F1PreW U X q p t) : X q = U.a q p := hpre.1.1.2.2.2 p q hpre.2.2.1

lemma q_none (hpre : F1PreW U X q p t) : ∀ y, ¬ Resents U X q y :=
  fun y h => hpre.1.2 p q y hpre.2.2.1 h

lemma pbest (hpre : F1PreW U X q p t) : ∀ l, I.v p (U.a p l) ≤ I.v p (U.a p q) := by
  intro l
  by_cases hl : l = p
  · subst hl
    have : U.a l l = ∅ := Finset.subset_empty.1 ((a_sub U l l).trans (by rw [Eij_self]))
    rw [this]; exact v_empty_le _ _
  · exact hpre.2.2.2.2.2.2.2.2 l hl

lemma Y_t : f1Assign U X q p t t = U.a t p ∪ (Bset U t \ I.graph.Eij t p) := by
  simp [f1Assign]

lemma Y_p (h : p ≠ t) : f1Assign U X q p t p = U.a p q := by
  simp [f1Assign, h]

lemma Y_q (h1 : q ≠ t) (h2 : q ≠ p) : f1Assign U X q p t q = ∅ := by
  simp [f1Assign, h1, h2]

lemma Y_o {j : Fin n} (h1 : j ≠ t) (h2 : j ≠ p) (h3 : j ≠ q) :
    f1Assign U X q p t j = if X j ⊆ I.graph.Eij j t then U.a j t else X j := by
  simp [f1Assign, h1, h2, h3]

lemma Yt_sub : U.a t p ∪ (Bset U t \ I.graph.Eij t p) ⊆ I.graph.E t :=
  Finset.union_subset ((a_sub U t p).trans (Eij_subset_E _ _ _))
    (Finset.sdiff_subset.trans (Bset_sub U t))

lemma Yt_inter {k : Fin n} (hkt : k ≠ t) (hkp : k ≠ p) :
    (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) ∩ I.graph.Eij t k = U.b k t := by
  rw [Finset.union_inter_distrib_right,
    Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left (a_sub U t p) (Eij_disj (Ne.symm hkp))),
    Finset.empty_union, ← Bset_inter U hkt]
  ext g; simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun h3 => Finset.disjoint_left.1 (Eij_disj (Ne.symm hkp)) h3 h2⟩, h2⟩

lemma Yt_inter_p : (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) ∩ I.graph.Eij t p = U.a t p := by
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 (a_sub U t p)]
  have : (Bset U t \ I.graph.Eij t p) ∩ I.graph.Eij t p = ∅ := by
    ext g; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]; tauto
  rw [this, Finset.union_empty]

/-- The bundle of an agent outside `{t, p, q}` in `f1Assign`. -/
lemma Y_other (hpre : F1PreW U X q p t) {j : Fin n} (h1 : j ≠ t) (h2 : j ≠ p) (h3 : j ≠ q) :
    (f1Assign U X q p t j = U.a j t ∧ I.v j (X j) ≤ I.v j (U.a j t)) ∨
      (f1Assign U X q p t j = X j ∧ Disjoint (X j) (I.graph.E t) ∧
        HoldsExactlyOneUnit U X j) := by
  rw [Y_o U h1 h2 h3]
  rcases hpre.2.2.2.2.2.2.1 j h1 with h0 | ⟨k, hk, hX⟩
  · rw [if_pos (by rw [h0]; exact Finset.empty_subset _)]
    left; exact ⟨rfl, by rw [h0]; exact v_empty_le _ _⟩
  split_ifs with hs
  · left; refine ⟨rfl, ?_⟩
    by_cases hkt : k = t
    · subst hkt
      rcases hX with h | h
      · rw [h]
      · rw [h]; exact le_trans (le_max_right _ _) (U.balanced j _).1
    · have : X j = ∅ := Finset.subset_empty.1 (fun g hg =>
        absurd (hs hg) (Finset.disjoint_left.1 (Eij_disj hkt) (single_sub U hX hg)))
      rw [this]; exact v_empty_le _ _
  · right; refine ⟨rfl, ?_, ⟨k, hk, hX⟩⟩
    have hkt : k ≠ t := by rintro rfl; exact hs (single_sub U hX)
    exact Finset.disjoint_of_subset_left (single_sub U hX) (Eij_E_disj (Ne.symm h1) (Ne.symm hkt))

lemma Y_orient (hpre : F1PreW U X q p t) : IsOrientation I.graph (f1Assign U X q p t) := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  have hpt : p ≠ t := Ne.symm htp
  have hO := hpre.1.1.1
  have hYp := Y_p U (X := X) (q := q) hpt
  have hYq := Y_q U (X := X) (p := p) hqt (Ne.symm hpq)
  have hYt := Y_t U (X := X) (t := t) (p := p) (q := q)
  set Y := f1Assign U X q p t
  have cls : ∀ x, x = t ∨ x = p ∨ x = q ∨ (x ≠ t ∧ x ≠ p ∧ x ≠ q ∧ Y x = U.a x t) ∨
      (x ≠ t ∧ x ≠ p ∧ x ≠ q ∧ Y x = X x ∧ Disjoint (X x) (I.graph.E t)) := by
    intro x
    by_cases h1 : x = t; · exact Or.inl h1
    by_cases h2 : x = p; · exact Or.inr (Or.inl h2)
    by_cases h3 : x = q; · exact Or.inr (Or.inr (Or.inl h3))
    rcases Y_other U hpre h1 h2 h3 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h.1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h.1, h.2.1⟩)))
  have hsub : ∀ x, Y x ⊆ I.graph.E x := by
    intro x
    rcases cls x with rfl | rfl | rfl | ⟨-, -, -, h⟩ | ⟨-, -, -, h, -⟩
    · rw [hYt]; exact Yt_sub U
    · rw [hYp]; exact (a_sub U _ q).trans (Eij_subset_E _ _ _)
    · rw [hYq]; exact Finset.empty_subset _
    · rw [h]; exact (a_sub U x t).trans (Eij_subset_E _ _ _)
    · rw [h]; exact hO.2 x
  have Dt : ∀ y, y ≠ t → Disjoint (Y t) (Y y) := by
    intro y hy
    rcases cls y with h | rfl | rfl | ⟨-, hyp, -, h⟩ | ⟨-, -, -, h, hd⟩
    · exact absurd h hy
    · rw [hYp]; exact (disj_of_E (a_sub U y q) (hsub t) (Ne.symm hpt) (Ne.symm hqt)).symm
    · rw [hYq]; exact Finset.disjoint_empty_right _
    · rw [hYt, h, Finset.disjoint_left]; intro g hg hga
      have hgE : g ∈ I.graph.Eij t y := by rw [Eij_comm]; exact a_sub U y t hga
      have : g ∈ U.b y t := by
        rw [← Yt_inter U hy hyp]; exact Finset.mem_inter.2 ⟨hg, hgE⟩
      exact Finset.disjoint_left.1 (U.disjoint y t) hga this
    · rw [h]; exact (Finset.disjoint_of_subset_left (hsub t) hd.symm)
  have Dn : ∀ x y, x ≠ t → y ≠ t → x ≠ y → Disjoint (Y x) (Y y) := by
    intro x y hx hy hxy
    rcases cls x with h | rfl | rfl | ⟨-, hxp, hxq, hx'⟩ | ⟨-, hxp, hxq, hx', hxd⟩
    · exact absurd h hx
    · rw [hYp]
      rcases cls y with h | rfl | rfl | ⟨-, hyp, hyq, h⟩ | ⟨-, hyp, hyq, h, -⟩
      · exact absurd h hy
      · exact absurd rfl hxy
      · rw [hYq]; exact Finset.disjoint_empty_right _
      · rw [h]; exact disj_of_E (a_sub U _ q) ((a_sub U y t).trans (Eij_subset_E _ _ _))
          hyp hyq
      · rw [h]; exact disj_of_E (a_sub U x q) (hO.2 y) (Ne.symm hxy) hyq
    · rw [hYq]; exact Finset.disjoint_empty_left _
    · rw [hx']
      rcases cls y with h | rfl | rfl | ⟨-, -, -, h⟩ | ⟨-, -, -, h, hd⟩
      · exact absurd h hy
      · rw [hYp]; exact (disj_of_E (a_sub U y q) ((a_sub U x t).trans (Eij_subset_E _ _ _))
          hxp hxq).symm
      · rw [hYq]; exact Finset.disjoint_empty_right _
      · rw [h]; exact disj_of_E (a_sub U x t) ((a_sub U y t).trans (Eij_subset_E _ _ _))
          (Ne.symm hxy) hy
      · rw [h]; refine Finset.disjoint_of_subset_left ?_ hd.symm
        intro g hg
        have : g ∈ I.graph.Eij t x := by rw [Eij_comm]; exact a_sub U x t hg
        exact Eij_subset_E _ _ _ this
    · rw [hx']
      rcases cls y with h | rfl | rfl | ⟨-, -, -, h⟩ | ⟨-, -, -, h, -⟩
      · exact absurd h hy
      · rw [hYp]; exact (disj_of_E (a_sub U y q) (hO.2 x) hxp hxq).symm
      · rw [hYq]; exact Finset.disjoint_empty_right _
      · rw [h]; refine Finset.disjoint_of_subset_right ?_ hxd
        intro g hg
        have : g ∈ I.graph.Eij t y := by rw [Eij_comm]; exact a_sub U y t hg
        exact Eij_subset_E _ _ _ this
      · rw [h]; exact hO.1 hxy
  refine ⟨fun x y hxy => ?_, hsub⟩
  show Disjoint (Y x) (Y y)
  by_cases hx : x = t
  · subst hx; exact Dt y (Ne.symm hxy)
  by_cases hy : y = t
  · subst hy; exact (Dt x hxy).symm
  exact Dn x y hx hy hxy

/-- Update F1 strictly improves `t`'s bundle (Observation 2.1 with `a_{p,t} ⪯_t a_{t,p}`). -/
lemma t_improve (hI : I.Cancelable) (hpre : F1PreW U X q p t) :
    I.v t (X t) < I.v t (f1Assign U X q p t t) := by
  rw [Y_t]
  have hD : Dset U X t ⊆ Bset U t \ I.graph.Eij t p := by
    intro g hg
    simp only [Dset, Finset.mem_biUnion, resentedSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hg
    obtain ⟨r, hr, hgr⟩ := hg
    have hrp : r ≠ p := fun e => p_nr U hpre (e ▸ hr)
    have hrt : r ≠ t := fun e => hpre.2.2.2.1 (e ▸ hr)
    have hgE : g ∈ I.graph.Eij t r := by rw [Eij_comm]; exact b_sub U r t hgr
    refine Finset.mem_sdiff.2 ⟨?_, fun h => Finset.disjoint_left.1 (Eij_disj hrp) hgE h⟩
    simp only [Bset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨r, hrt, hgr⟩
  have hS : U.a p t ∪ U.a t p ⊆ I.graph.Eij t p :=
    Finset.union_subset (by rw [Eij_comm]; exact a_sub U p t) (a_sub U t p)
  have hdisj : Disjoint (U.a p t ∪ U.a t p) (Dset U X t ∪ Dset U X t) := by
    rw [Finset.union_self, Finset.disjoint_left]
    intro g hg hgD
    exact (Finset.mem_sdiff.1 (hD hgD)).2 (hS hg)
  have h1 : I.v t (U.a p t ∪ Dset U X t) ≤ I.v t (U.a t p ∪ Dset U X t) :=
    observation_2_1 I.toFairDivisionInstance t (hI t) (U.a p t) (U.a t p) (Dset U X t)
      (Dset U X t) ((le_max_left _ _).trans (U.balanced t p).1) le_rfl hdisj
  have h2 : I.v t (U.a t p ∪ Dset U X t) ≤ I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) :=
    mono (Finset.union_subset_union (Finset.Subset.refl _) hD)
  exact lt_of_lt_of_le hpre.2.2.2.2.1 h2

end F1a

end EFXMultigraph.GB

namespace EFXMultigraph.GB

open EFXMultigraph

section F1b

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {t p q : Fin n}

lemma cand_bpq (hpre : F1PreW U X q p t) :
    FreeCandidate U (f1Assign U X q p t) q (U.b p q) := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  refine ⟨⟨p, hpq, Or.inr rfl⟩, ?_⟩
  rw [Finset.disjoint_left]; intro g hg hA
  rw [mem_allocated] at hA; obtain ⟨z, hz⟩ := hA
  rcases holder (Y_orient U hpre) (b_sub U p q hg) hz with rfl | rfl
  · rw [Y_p U (Ne.symm htp)] at hz; exact Finset.disjoint_left.1 (U.disjoint z q) hz hg
  · rw [Y_q U hqt (Ne.symm hpq)] at hz; simp at hz

lemma choose_facts (hpre : F1PreW U X q p t) {B : Finset (Fin m)}
    (hB : IsChoose U (f1Assign U X q p t) q B) :
    (∃ k, k ≠ q ∧ (B = U.a q k ∨ B = U.b k q)) ∧ Disjoint B (allocated (f1Assign U X q p t)) ∧
      ∀ D, FreeCandidate U (f1Assign U X q p t) q D → I.v q D ≤ I.v q B := by
  obtain ⟨⟨⟨k, hk, h⟩, hd⟩, hmax⟩ := hB.1 ⟨_, cand_bpq U hpre⟩
  exact ⟨⟨k, hk, h⟩, hd, hmax⟩

lemma Xq_orient (hpre : F1PreW U X q p t) {B : Finset (Fin m)}
    (hB : IsChoose U (f1Assign U X q p t) q B) :
    IsOrientation I.graph (Function.update (f1Assign U X q p t) q B) := by
  obtain ⟨⟨k, hk, hBk⟩, hd, -⟩ := choose_facts U hpre hB
  have hO := Y_orient U hpre
  set Y := f1Assign U X q p t
  have hBsub : B ⊆ I.graph.E q := (single_sub U (Y := fun _ => B) (x := q) hBk).trans
    (Eij_subset_E _ _ _)
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · show Disjoint (Function.update Y q B x) (Function.update Y q B y)
    have key : ∀ y, y ≠ q → Disjoint B (Y y) := fun y _ =>
      Finset.disjoint_of_subset_right (fun g hg => mem_allocated.2 ⟨y, hg⟩) hd
    by_cases hx : x = q
    · subst hx; rw [Function.update_self, Function.update_of_ne (Ne.symm hxy)]
      exact key y (Ne.symm hxy)
    by_cases hy : y = q
    · subst hy; rw [Function.update_self, Function.update_of_ne hxy]; exact (key x hxy).symm
    rw [Function.update_of_ne hx, Function.update_of_ne hy]; exact hO.1 hxy
  · by_cases hx : x = q
    · subst hx; rw [Function.update_self]; exact hBsub
    · rw [Function.update_of_ne hx]; exact hO.2 x

lemma Xq_holds (hpre : F1PreW U X q p t) {B : Finset (Fin m)}
    (hB : IsChoose U (f1Assign U X q p t) q B) (x : Fin n) :
    ∀ k, k ≠ x → Holds I.graph (Function.update (f1Assign U X q p t) q B) x k (U.a x k) ∨
      Holds I.graph (Function.update (f1Assign U X q p t) q B) x k (U.b k x) ∨
      Holds I.graph (Function.update (f1Assign U X q p t) q B) x k ∅ := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  obtain ⟨⟨k0, hk0, hBk⟩, -, -⟩ := choose_facts U hpre hB
  by_cases hxq : x = q
  · subst hxq
    exact holds_single U hk0 (by rw [Function.update_self]; exact hBk)
  have hX : ∀ y, y ≠ q → Function.update (f1Assign U X q p t) q B y = f1Assign U X q p t y :=
    fun y hy => Function.update_of_ne hy _ _
  by_cases hxp : x = p
  · subst hxp
    exact holds_single U hpq.symm (by rw [hX _ hxq, Y_p U (Ne.symm htp)]; exact Or.inl rfl)
  by_cases hxt : x = t
  · subst hxt
    intro k hk; unfold Holds; rw [hX _ hxq, Y_t]
    by_cases hkp : k = p
    · subst hkp; left; exact Yt_inter_p U
    · right; left; exact Yt_inter U hk hkp
  rcases Y_other U hpre hxt hxp hxq with h | h
  · exact holds_single U (Ne.symm hxt) (by rw [hX _ hxq, h.1]; exact Or.inl rfl)
  · intro k hk; unfold Holds; rw [hX _ hxq, h.1]
    exact (hpre.1.1.2.1 x).1 k hk

lemma Xq_val (hI : I.Cancelable) (hpre : F1PreW U X q p t) {x : Fin n} (hxq : x ≠ q)
    (hxp : x ≠ p) : I.v x (X x) ≤ I.v x (f1Assign U X q p t x) := by
  by_cases hxt : x = t
  · subst hxt; exact le_of_lt (t_improve U hI hpre)
  rcases Y_other U hpre hxt hxp hxq with h | h
  · rw [h.1]; exact h.2
  · rw [h.1]

/-- Resentment in `X̂` from an agent other than `q`. -/
lemma Xq_res (hI : I.Cancelable) (hpre : F1PreW U X q p t) {B : Finset (Fin m)}
    {x y : Fin n} (hxq : x ≠ q)
    (h : Resents U (Function.update (f1Assign U X q p t) q B) x y) :
    x ≠ p ∧ Resents U X x y ∧ y ≠ t ∧ y ≠ p ∧ y ≠ q ∧ X y = U.a y x ∧
      Function.update (f1Assign U X q p t) q B y = U.a y x := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  obtain ⟨⟨hO, hUn, hF, h4⟩, hh⟩ := hpre.1
  have htnr := hpre.2.2.2.1
  have hpnr := p_nr U hpre
  have hXq := Xq_eq U hpre
  rw [Resents, Function.update_of_ne hxq] at h
  have hxp : x ≠ p := by
    rintro rfl; rw [Y_p U (Ne.symm htp)] at h; exact absurd (pbest U hpre y) (not_le.2 h.2)
  have hXres : Resents U X x y := ⟨h.1, lt_of_le_of_lt (Xq_val U hI hpre hxq hxp) h.2⟩
  have hXy := h4 x y hXres
  have hyt : y ≠ t := by rintro rfl; exact htnr ⟨x, hXres⟩
  have hyp : y ≠ p := by rintro rfl; exact hpnr ⟨x, hXres⟩
  have hyq : y ≠ q := by
    rintro rfl
    have he := a_eq_empty U hxp (hXy.symm.trans hXq)
    exact no_resent_empty U hO hUn hXy he hXres
  refine ⟨hxp, hXres, hyt, hyp, hyq, hXy, ?_⟩
  rw [Function.update_of_ne hyq, Y_o U hyt hyp hyq]
  split_ifs with hs
  · by_cases hxt : x = t
    · subst hxt; rfl
    · exfalso
      have he : U.a y x = ∅ := Finset.subset_empty.1 (fun g hg =>
        absurd (hs (hXy ▸ hg)) (Finset.disjoint_left.1 (Eij_disj hxt) (a_sub U y x hg)))
      exact no_resent_empty U hO hUn hXy he hXres
  · exact hXy

/-- Resentment in `X̂` from `q`. -/
lemma Xq_res_q (hpre : F1PreW U X q p t) {B : Finset (Fin m)}
    (hB : IsChoose U (f1Assign U X q p t) q B) {y : Fin n}
    (h : Resents U (Function.update (f1Assign U X q p t) q B) q y) :
    y ≠ t ∧ y ≠ q ∧ Function.update (f1Assign U X q p t) q B y = U.a y q := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  obtain ⟨-, -, hmax⟩ := choose_facts U hpre hB
  have hO := Y_orient U hpre
  set Y := f1Assign U X q p t with hYdef
  rw [Resents, Function.update_self] at h
  have hyq : y ≠ q := fun e => h.1 e.symm
  have hnd : ¬ Disjoint (Y y) (U.a q y) := by
    intro hd
    refine absurd (hmax _ ⟨⟨y, hyq, Or.inl rfl⟩, ?_⟩) (not_le.2 h.2)
    rw [Finset.disjoint_left]; intro g hg hA
    rw [mem_allocated] at hA; obtain ⟨z, hz⟩ := hA
    rcases holder hO (a_sub U q y hg) hz with rfl | rfl
    · rw [hYdef, Y_q U hqt (Ne.symm hpq)] at hz; simp at hz
    · exact Finset.disjoint_left.1 hd hz hg
  have hyt : y ≠ t := by
    rintro rfl
    apply hnd; rw [Finset.disjoint_left]; intro g hg hga
    have hgE : g ∈ I.graph.Eij y q := by rw [Eij_comm]; exact a_sub U q y hga
    have : g ∈ U.b q y := by
      rw [← Yt_inter U hqt (Ne.symm hpq)]
      exact Finset.mem_inter.2 ⟨by rw [hYdef, Y_t] at hg; exact hg, hgE⟩
    exact Finset.disjoint_left.1 (U.disjoint q _) hga this
  refine ⟨hyt, hyq, ?_⟩
  rw [Function.update_of_ne hyq]
  have hsingle : ∃ k, k ≠ y ∧ (Y y = U.a y k ∨ Y y = U.b k y) := by
    by_cases hyp : y = p
    · subst hyp; exact ⟨q, hpq.symm, Or.inl (Y_p U (Ne.symm htp))⟩
    rcases Y_other U hpre hyt hyp hyq with h' | h'
    · exact ⟨t, Ne.symm hyt, Or.inl h'.1⟩
    · rw [hYdef, h'.1]; exact h'.2.2
  obtain ⟨k, hk, hYk⟩ := hsingle
  have hkq : k = q := by
    by_contra hkq
    apply hnd
    exact Finset.disjoint_of_subset_left (single_sub U hYk)
      (Finset.disjoint_of_subset_right (by rw [Eij_comm]; exact a_sub U q y) (Eij_disj hkq))
  subst hkq
  rcases hYk with h' | h'
  · exact h'
  · exfalso; apply hnd; rw [h']; exact (U.disjoint k y).symm

end F1b

end EFXMultigraph.GB

namespace EFXMultigraph.GB

open EFXMultigraph

section F1c

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {t p q : Fin n}

lemma alloc_Y_sub (hpre : F1PreW U X q p t) (B : Finset (Fin m)) :
    allocated (f1Assign U X q p t) ⊆ allocated (Function.update (f1Assign U X q p t) q B) := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  intro g hg; rw [mem_allocated] at hg ⊢; obtain ⟨z, hz⟩ := hg
  by_cases hzq : z = q
  · subst hzq; rw [Y_q U hqt (Ne.symm hpq)] at hz; simp at hz
  · exact ⟨z, by rw [Function.update_of_ne hzq]; exact hz⟩

lemma Xq_unit2 (hI : I.Cancelable) (hpre : F1PreW U X q p t) {B : Finset (Fin m)}
    (hB : IsChoose U (f1Assign U X q p t) q B) (x : Fin n) :
    ∀ C, U.IsUnit C → Disjoint C (allocated (Function.update (f1Assign U X q p t) q B)) →
      I.v x C ≤ I.v x (Function.update (f1Assign U X q p t) q B x) := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  have hpt : p ≠ t := Ne.symm htp
  obtain ⟨⟨hO, hUn, hF, h4⟩, hh⟩ := hpre.1
  obtain ⟨-, -, hmax⟩ := choose_facts U hpre hB
  have hOY := Y_orient U hpre
  have hall := alloc_Y_sub U hpre B
  by_cases hxq : x = q
  · subst hxq
    apply unitary2_of U; intro k hk; right; intro C hCsub hfree hshape
    rw [Function.update_self]
    have hfreeY := Finset.disjoint_of_subset_right hall hfree
    have hkh := Xq_holds U hpre hB k x (Ne.symm hk)
    unfold Holds at hkh
    rw [Function.update_of_ne hk] at hkh
    have hYq : f1Assign U X x p t x = ∅ := Y_q U hqt (Ne.symm hpq)
    have freeY : ∀ D, D ⊆ I.graph.Eij k x → Disjoint D (f1Assign U X x p t k ∩ I.graph.Eij k x) →
        Disjoint D (allocated (f1Assign U X x p t)) := by
      intro D hD hd
      rw [Finset.disjoint_left]; intro g hg hA
      rw [mem_allocated] at hA; obtain ⟨z, hz⟩ := hA
      rcases holder hOY (hD hg) hz with rfl | rfl
      · exact Finset.disjoint_left.1 hd hg (Finset.mem_inter.2 ⟨hz, hD hg⟩)
      · rw [hYq] at hz; simp at hz
    rcases hkh with h | h | h
    · have hbfree : Disjoint (U.b k x) (allocated (f1Assign U X x p t)) :=
        freeY _ (b_sub U k x) (by rw [h]; exact (U.disjoint k x).symm)
      have hbv := hmax _ ⟨⟨k, hk, Or.inr rfl⟩, hbfree⟩
      rcases hshape with e | e | e | e
      · exact hmax C ⟨⟨k, hk, Or.inl e⟩, hfreeY⟩
      · rw [e]; exact ((U.balanced x k).2.trans (min_le_right _ _)).trans hbv
      · have : C = ∅ := Finset.subset_empty.1 (fun g hg => absurd
          (mem_allocated.2 ⟨k, (Finset.mem_inter.1 (h ▸ e ▸ hg :
            g ∈ f1Assign U X x p t k ∩ I.graph.Eij k x)).1⟩)
          (Finset.disjoint_left.1 hfreeY hg))
        rw [this]; exact v_empty_le _ _
      · exact hmax C ⟨⟨k, hk, Or.inr e⟩, hfreeY⟩
    · have hafree : Disjoint (U.a x k) (allocated (f1Assign U X x p t)) :=
        freeY _ (by rw [Eij_comm]; exact a_sub U x k) (by rw [h]; exact U.disjoint x k)
      exact (unit_le_a U hshape).trans (hmax _ ⟨⟨k, hk, Or.inl rfl⟩, hafree⟩)
    · have hafree : Disjoint (U.a x k) (allocated (f1Assign U X x p t)) :=
        freeY _ (by rw [Eij_comm]; exact a_sub U x k) (by rw [h]; exact Finset.disjoint_empty_right _)
      exact (unit_le_a U hshape).trans (hmax _ ⟨⟨k, hk, Or.inl rfl⟩, hafree⟩)
  by_cases hxp : x = p
  · subst hxp
    apply unitary2_of U; intro k hk; left
    rw [Function.update_of_ne hxq, Y_p U hpt]; exact pbest U hpre k
  apply unitary2_of U; intro k hk
  by_cases hr : Resents U (Function.update (f1Assign U X q p t) q B) x k
  · right
    obtain ⟨-, hXres, hkt, hkp, hkq, hXk, hX'k⟩ := Xq_res U hI hpre hxq hr
    intro C hCsub hfree hshape
    by_cases hxt : x = t
    · subst hxt
      have : C = ∅ := by
        refine Finset.subset_empty.1 (fun g hg => absurd ?_ (Finset.disjoint_left.1 hfree hg))
        rw [mem_allocated]
        have hgE := hCsub hg
        have hgE' : g ∈ I.graph.Eij k x := by rw [Eij_comm]; exact hgE
        rw [← U.cover k x, Finset.mem_union] at hgE'
        rcases hgE' with h1 | h1
        · exact ⟨k, by rw [hX'k]; exact h1⟩
        · refine ⟨x, ?_⟩
          rw [Function.update_of_ne hxq, Y_t]
          have : g ∈ U.b k x := h1
          rw [← Yt_inter U hkt hkp] at this
          exact (Finset.mem_inter.1 this).1
      rw [this]; exact v_empty_le _ _
    · have h1 : X x ∩ I.graph.Eij x k ⊆ Function.update (f1Assign U X q p t) q B x := by
        rw [Function.update_of_ne hxq, Y_o U hxt hxp hxq]
        split_ifs with hs
        · intro g hg
          exact absurd (hs (Finset.mem_inter.1 hg).1)
            (Finset.disjoint_left.1 (Eij_disj hkt) (Finset.mem_inter.1 hg).2)
        · exact Finset.inter_subset_left
      have h2 : X k ∩ I.graph.Eij x k ⊆ Function.update (f1Assign U X q p t) q B k := by
        rw [hX'k, ← hXk]; exact Finset.inter_subset_left
      have hfX := free_transfer hO hCsub h1 h2 hfree
      have hunit : U.IsUnit C := by
        rcases hshape with e | e | e | e
        · exact ⟨x, k, Ne.symm hk, Or.inl e⟩
        · exact ⟨x, k, Ne.symm hk, Or.inr e⟩
        · exact ⟨k, x, hk, Or.inl e⟩
        · exact ⟨k, x, hk, Or.inr e⟩
      rw [Function.update_of_ne hxq]
      exact ((hUn x).2 C hunit hfX).trans (Xq_val U hI hpre hxq hxp)
  · left; exact not_lt.1 (fun hlt => hr ⟨Ne.symm hk, hlt⟩)

lemma Xq_basic (hI : I.Cancelable) (hpre : F1PreW U X q p t) {B : Finset (Fin m)}
    (hB : IsChoose U (f1Assign U X q p t) q B) :
    IsBasic U (Function.update (f1Assign U X q p t) q B) ∧
      ¬ IsResented U (Function.update (f1Assign U X q p t) q B) q ∧
      (∀ x y z, Resents U (Function.update (f1Assign U X q p t) q B) x y →
        Resents U (Function.update (f1Assign U X q p t) q B) y z → x = q ∨ y = q ∨ z = q) := by
  have hh := hpre.1.2
  set X' := Function.update (f1Assign U X q p t) q B with hX'
  have hO' : IsOrientation I.graph X' := Xq_orient U hpre hB
  have hU' : IsUnitary U X' := fun x => ⟨Xq_holds U hpre hB x, Xq_unit2 U hI hpre hB x⟩
  have res4 : ∀ x y, Resents U X' x y → X' y = U.a y x := by
    intro x y h
    by_cases hxq : x = q
    · subst hxq; exact (Xq_res_q U hpre hB h).2.2
    · exact (Xq_res U hI hpre hxq h).2.2.2.2.2.2
  have qnr : ¬ IsResented U X' q := by
    rintro ⟨x, h⟩
    exact (Xq_res U hI hpre (fun e => h.1 e) h).2.2.2.2.1 rfl
  have nopath : ∀ x y z, x ≠ q → Resents U X' x y → ¬ Resents U X' y z := by
    intro x y z hxq h1 h2
    obtain ⟨-, hX1, -, -, hyq, -⟩ := Xq_res U hI hpre hxq h1
    obtain ⟨-, hX2, -⟩ := Xq_res U hI hpre hyq h2
    exact hh x y z hX1 hX2
  let f : Fin n → ℕ := fun x => if x = q then 2 else if ∃ y, Resents U X' x y then 1 else 0
  have hf : ∀ u w, Resents U X' u w → f w < f u := by
    intro u w h
    have hwq : w ≠ q := fun e => qnr ⟨u, e ▸ h⟩
    by_cases huq : u = q
    · simp only [f, if_pos huq, if_neg hwq]; split_ifs <;> omega
    · have hnw : ¬ ∃ z, Resents U X' w z := fun ⟨z, hz⟩ => nopath u w z huq h hz
      simp only [f, if_neg huq, if_neg hwq, if_neg hnw, if_pos (⟨w, h⟩ : ∃ y, Resents U X' u y)]
      omega
  refine ⟨⟨hO', hU', ⟨acyc_of_rank f hf ?_, fun u w h1 h2 => ?_⟩, res4⟩, qnr, ?_⟩
  · intro w u u' hu hu'
    by_contra hne
    have e : U.a w u = U.a w u' := (res4 u w hu).symm.trans (res4 u' w hu')
    exact no_resent_empty U hO' hU' (res4 u w hu) (a_eq_empty U hne e) hu
  · have := hf u w h1; have := hf w u h2; omega
  · intro x y z h1 h2
    by_cases hxq : x = q
    · exact Or.inl hxq
    · exact absurd h2 (nopath x y z hxq h1)

lemma t_not_res (hI : I.Cancelable) (hpre : F1PreW U X q p t) {B : Finset (Fin m)}
    (hB : IsChoose U (f1Assign U X q p t) q B) :
    ¬ IsResented U (Function.update (f1Assign U X q p t) q B) t := by
  rintro ⟨x, h⟩
  by_cases hxq : x = q
  · subst hxq; exact (Xq_res_q U hpre hB h).1 rfl
  · exact (Xq_res U hI hpre hxq h).2.2.1 rfl

lemma memH {x : Fin n} :
    x ∈ (insert t (insert p (resentedBy U X t)) : Finset (Fin n)) ↔
      x = t ∨ x = p ∨ Resents U X t x := by
  simp [resentedBy]

lemma Rt_val (hpre : F1PreW U X q p t) (B : Finset (Fin m)) {x : Fin n} (hx : Resents U X t x) :
    x ≠ t ∧ x ≠ p ∧ x ≠ q ∧ Function.update (f1Assign U X q p t) q B x = U.a x t := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  have hxt : x ≠ t := hx.1.symm
  have hxp : x ≠ p := fun e => p_nr U hpre ⟨t, e ▸ hx⟩
  have hXx : X x = U.a x t := hpre.1.1.2.2.2 t x hx
  have hxq : x ≠ q := by
    rintro rfl
    have hXq := Xq_eq U hpre
    have he := a_eq_empty U htp (hXx.symm.trans hXq)
    exact no_resent_empty U hpre.1.1.1 hpre.1.1.2.1 hXx he hx
  refine ⟨hxt, hxp, hxq, ?_⟩
  rw [Function.update_of_ne hxq, Y_o U hxt hxp hxq, if_pos (by rw [hXx]; exact a_sub U x t)]

lemma Xq_h1 (hpre : F1PreW U X q p t) (B : Finset (Fin m)) :
    ∀ r, r ∉ (insert t (insert p (resentedBy U X t)) : Finset (Fin n)) →
      ((insert t (insert p (resentedBy U X t)) : Finset (Fin n)).erase p).Nonempty →
      ∃ i ∈ (insert t (insert p (resentedBy U X t)) : Finset (Fin n)).erase p,
        (∀ l ∈ (insert t (insert p (resentedBy U X t)) : Finset (Fin n)).erase p,
          I.v r (U.a r l) ≤ I.v r (U.a r i)) ∧
        (Disjoint (Function.update (f1Assign U X q p t) q B i) (U.a i r) ∨
          Disjoint (Function.update (f1Assign U X q p t) q B i) (U.a r i)) := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  intro r hr hne
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun l => I.v r (U.a r l)) hne
  refine ⟨i, hi, hmax, ?_⟩
  rw [Finset.mem_erase, memH] at hi
  rw [memH] at hr
  have hrt : r ≠ t := fun e => hr (Or.inl e)
  have hrp : r ≠ p := fun e => hr (Or.inr (Or.inl e))
  obtain ⟨hip, hi⟩ := hi
  rcases hi with rfl | rfl | hti
  · right
    rw [Function.update_of_ne (Ne.symm hqt), Y_t, Finset.disjoint_left]
    intro g hg hga
    have hgE : g ∈ I.graph.Eij i r := by rw [Eij_comm]; exact a_sub U r i hga
    have : g ∈ U.b r i := by rw [← Yt_inter U hrt hrp]; exact Finset.mem_inter.2 ⟨hg, hgE⟩
    exact Finset.disjoint_left.1 (U.disjoint r i) hga this
  · exact absurd rfl hip
  · left
    rw [(Rt_val U hpre B hti).2.2.2]
    exact Finset.disjoint_of_subset_left (a_sub U i t)
      (Finset.disjoint_of_subset_right (a_sub U i r) (Eij_disj (Ne.symm hrt)))

lemma Xq_h4 (hpre : F1PreW U X q p t) {B : Finset (Fin m)}
    (hB : IsChoose U (f1Assign U X q p t) q B) :
    ∀ x, x ∉ (insert t (insert p (resentedBy U X t)) : Finset (Fin n)) →
      HoldsExactlyOneUnit U (Function.update (f1Assign U X q p t) q B) x := by
  obtain ⟨⟨k, hk, hBk⟩, -, -⟩ := choose_facts U hpre hB
  intro x hx
  rw [memH] at hx
  have hxt : x ≠ t := fun e => hx (Or.inl e)
  have hxp : x ≠ p := fun e => hx (Or.inr (Or.inl e))
  by_cases hxq : x = q
  · subst hxq; exact ⟨k, hk, by rw [Function.update_self]; exact hBk⟩
  unfold HoldsExactlyOneUnit
  rw [Function.update_of_ne hxq]
  rcases Y_other U hpre hxt hxp hxq with h | h
  · exact ⟨t, Ne.symm hxt, Or.inl h.1⟩
  · rw [h.1]; exact h.2.2

lemma Xq_p (hpre : F1PreW U X q p t) (B : Finset (Fin m)) :
    Function.update (f1Assign U X q p t) q B p = U.a p q ∧
      ∀ y, ¬ Resents U (Function.update (f1Assign U X q p t) q B) p y := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  have hXp : Function.update (f1Assign U X q p t) q B p = U.a p q := by
    rw [Function.update_of_ne hpq, Y_p U (Ne.symm htp)]
  refine ⟨hXp, fun y h => ?_⟩
  rw [Resents, hXp] at h
  exact absurd (pbest U hpre y) (not_le.2 h.2)

end F1c

end EFXMultigraph.GB

namespace EFXMultigraph.GB

open EFXMultigraph

section F1d

variable {n m : ℕ}

lemma piece_abs {V : Finset (Fin m) → ℝ} (hV : ∀ S T, S ⊆ T → V S ≤ V T)
    {E a b a' b' P P' Q : Finset (Fin m)} (ha : a ⊆ E) (hb : b = E \ a) (hb' : b' = E \ a')
    (hVb : V b ≤ V a) (hVb' : V b' ≤ V a)
    (hP : P = a' ∨ P = b ∨ P = ∅) (hP' : P' = a' ∨ P' = b ∨ P' = ∅)
    (hQ : Q = a ∨ Q = b' ∨ Q = ∅)
    (pres : ∀ B, (B = a ∨ B = b ∨ B = a') → ¬ Disjoint B P → ¬ Disjoint B P')
    (hres : Q ≠ ∅ → V a ≤ V Q ∨ (P = a' ∧ a'.Nonempty)) :
    V (if P' = ∅ then a else E \ P') ≤
      V ((if Q = ∅ then (if P = ∅ then a else E \ P) else ∅) ∪ Q) := by
  have hEb : E \ b = a := by
    rw [hb]; ext g; simp only [Finset.mem_sdiff, not_and, not_not]
    exact ⟨fun h => h.2 h.1, fun h => ⟨ha h, fun _ => h⟩⟩
  have nd : ∀ S : Finset (Fin m), S.Nonempty → ¬ Disjoint S S := fun S hS h =>
    hS.ne_empty (Finset.disjoint_self_iff_empty _ |>.1 h)
  have hab : Disjoint a b := by rw [hb]; exact Finset.disjoint_sdiff
  have key : P = a' → P' = b → V a ≤ V b' := by
    intro h1 h3; apply hV; rw [hb']; intro g hg; rw [Finset.mem_sdiff]
    refine ⟨ha hg, fun hg' => ?_⟩
    have := pres a (Or.inl rfl) (by rw [h1]; exact Finset.not_disjoint_iff.2 ⟨g, hg, hg'⟩)
    rw [h3] at this; exact this hab
  by_cases hP'0 : P' = ∅
  · rw [if_pos hP'0]
    by_cases hQ0 : Q = ∅
    · rw [if_pos hQ0, hQ0, Finset.union_empty]
      by_cases hP0 : P = ∅
      · rw [if_pos hP0]
      · exfalso
        have hsh : P = a ∨ P = b ∨ P = a' := by
          rcases hP with h | h | h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact absurd h hP0
        have := pres P hsh (nd P (Finset.nonempty_iff_ne_empty.2 hP0))
        rw [hP'0] at this; exact this (Finset.disjoint_empty_right _)
    · rw [if_neg hQ0, Finset.empty_union]
      rcases hres hQ0 with h | ⟨h1, h2⟩
      · exact h
      · exfalso
        have := pres a' (Or.inr (Or.inr rfl)) (by rw [h1]; exact nd _ h2)
        rw [hP'0] at this; exact this (Finset.disjoint_empty_right _)
  · rw [if_neg hP'0]
    rcases hP' with h' | h' | h'
    · rw [h', ← hb']
      by_cases hQ0 : Q = ∅
      · rw [if_pos hQ0, hQ0, Finset.union_empty]
        split_ifs with hP0
        · exact hVb'
        · rcases hP with h | h | h
          · rw [h, ← hb']
          · rw [h, hEb]; exact hVb'
          · exact absurd h hP0
      · rw [if_neg hQ0, Finset.empty_union]
        rcases hQ with h | h | h
        · rw [h]; exact hVb'
        · rw [h]
        · exact absurd h hQ0
    · rw [h', hEb]
      by_cases hQ0 : Q = ∅
      · rw [if_pos hQ0, hQ0, Finset.union_empty]
        split_ifs with hP0
        · exact le_rfl
        · rcases hP with h | h | h
          · rw [h, ← hb']; exact key h h'
          · rw [h, hEb]
          · exact absurd h hP0
      · rw [if_neg hQ0, Finset.empty_union]
        rcases hres hQ0 with h | ⟨h1, -⟩
        · exact h
        · rcases hQ with h | h | h
          · rw [h]
          · rw [h]; exact key h1 h'
          · exact absurd h hQ0
    · exact absurd h' hP'0

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma sd_eq (E S : Finset (Fin m)) : E \ S = E \ (S ∩ E) := by
  ext g; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto

lemma TE (A S E : Finset (Fin m)) : (A ∪ S) ∩ E = A ∩ E ∪ S ∩ E := by
  ext g; simp only [Finset.mem_inter, Finset.mem_union]; tauto

lemma amo_sub {Y : Alloc n m} {x y : Fin n} (h : HoldsAtMostOneUnit U Y x)
    (hne : Y x ∩ I.graph.Eij x y ≠ ∅) : Y x ⊆ I.graph.Eij x y := by
  rcases h with h | ⟨l, -, hs⟩
  · rw [h, Finset.empty_inter] at hne; exact absurd rfl hne
  · have hsub := single_sub U hs
    by_cases hly : l = y
    · subst hly; exact hsub
    · exfalso; apply hne
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hsub (Eij_disj hly))

variable {X : Alloc n m} {t p q : Fin n}

lemma fp5_main (hI : I.Cancelable) (hpre : F1PreW U X q p t)
    (hprop : ∀ p' q', Resents U X p' q' → p' ≠ t → MostResents U X p' q' →
      I.v p' (Aset U X p' ∪ X p') ≤ I.v p' (U.a p' q'))
    {Xh X' : Alloc n m}
    (hXh : ∀ y, y ≠ p → y ≠ q → y ≠ t → Xh y ∩ I.graph.Eij p y = X y ∩ I.graph.Eij p y)
    (hO' : IsOrientation I.graph X') (hU' : IsUnitary U X') (hX'p : X' p = U.a p q)
    (pres : ∀ y, y ≠ p → y ≠ q → ∀ B : Finset (Fin m),
      (B = U.a p y ∨ B = U.b p y ∨ B = U.a y p ∨ B = U.b y p) →
        ¬ Disjoint B (allocated Xh) → ¬ Disjoint B (allocated X')) :
    FP5 U X' t p q := by
  have hh := hpre.1
  have hO := hh.1.1
  have hUn := hh.1.2.1
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  have hpt : p ≠ t := Ne.symm htp
  have hres_pq := hpre.2.2.1
  have hmost := hpre.2.2.2.2.2.2.2
  have hamo := hpre.2.2.2.2.2.2.1
  have htnr := hpre.2.2.2.1
  have hnposs := hpre.2.2.2.2.2.1
  have hXq := Xq_eq U hpre
  have haqp : U.a q p ≠ ∅ := fun e => no_resent_empty U hO hUn hXq e hres_pq
  unfold FP5; rw [hX'p]
  refine le_trans ?_ (hprop p q hres_pq hpt hmost)
  apply pw I p (hI p)
  intro y
  by_cases hyp : y = p
  · subst hyp; rw [Eij_self, Finset.inter_empty, Finset.inter_empty]
  by_cases hyq : y = q
  · subst hyq
    refine le_trans (mono (?_ : _ ⊆ U.b y p)) ?_
    · intro g hg
      obtain ⟨hgS, hgE⟩ := Finset.mem_inter.1 hg
      simp only [Finset.mem_union, Finset.mem_sdiff] at hgS
      rcases hgS with ((⟨-, hn⟩ | h) | h)
      · exact absurd (Or.inl hgE) hn
      · exact h
      · exact absurd (a_sub U p t h) (Finset.disjoint_left.1 (Eij_disj hqt) hgE)
    · rw [TE]
      rcases (hUn p).1 y hpq.symm with h | h | h <;> unfold Holds at h
      · exfalso
        exact absurd (mono (h ▸ Finset.inter_subset_left : U.a p y ⊆ X p)) (not_le.2 hres_pq.2)
      · apply mono; rw [h]; exact Finset.subset_union_right
      · apply mono; intro g hg
        apply Finset.mem_union_left
        have hne : X y ∩ I.graph.Eij p y ≠ ∅ := by
          rw [hXq, Finset.inter_eq_left.2 (by rw [Eij_comm]; exact a_sub U y p)]; exact haqp
        rw [Aset_inter U X p y hpq.symm, if_pos h, if_neg hne]
        have hgE : g ∈ I.graph.Eij p y := by rw [Eij_comm]; exact b_sub U y p hg
        refine Finset.mem_sdiff.2 ⟨hgE, fun hgX => ?_⟩
        rw [hXq] at hgX
        exact Finset.disjoint_left.1 (U.disjoint y p) hgX hg
  by_cases hyt : y = t
  · subst hyt
    refine le_trans (mono (?_ : _ ⊆ U.a p y)) ?_
    · intro g hg
      obtain ⟨hgS, hgE⟩ := Finset.mem_inter.1 hg
      simp only [Finset.mem_union, Finset.mem_sdiff] at hgS
      rcases hgS with ((⟨-, hn⟩ | h) | h)
      · exact absurd (Or.inr hgE) hn
      · have hq : g ∈ I.graph.Eij p q := by rw [Eij_comm]; exact b_sub U q p h
        exact absurd hgE (Finset.disjoint_left.1 (Eij_disj hqt) hq)
      · exact h
    · rw [TE]
      by_cases hQ : X p ∩ I.graph.Eij p y = ∅
      · by_cases hXt : X y ∩ I.graph.Eij p y = ∅
        · apply mono; rw [Aset_inter U X p y htp, if_pos hQ, if_pos hXt]
          exact Finset.subset_union_left
        · have hHt := (hUn y).1 p hpt
          rcases hHt with h | h | h
          · exfalso; apply hnposs
            refine ⟨Finset.nonempty_iff_ne_empty.2 (fun e => hXt ?_), h⟩
            unfold Holds at h; rw [Eij_comm, h, e]
          · unfold Holds at h
            apply mono; rw [Aset_inter U X p y htp, if_pos hQ, if_neg hXt]
            intro g hg; apply Finset.mem_union_left
            refine Finset.mem_sdiff.2 ⟨a_sub U p y hg, fun hgX => ?_⟩
            have : g ∈ X y ∩ I.graph.Eij y p :=
              Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact a_sub U p y hg⟩
            rw [h] at this
            exact Finset.disjoint_left.1 (U.disjoint p y) hg this
          · exfalso; unfold Holds at h; rw [Eij_comm] at h; exact hXt h
      · have hsub := amo_sub U (hamo p hpt) hQ
        have hnr : ¬ Resents U X p y := fun h => htnr ⟨p, h⟩
        have h1 : I.v p (U.a p y) ≤ I.v p (X p) := not_lt.1 (fun hlt => hnr ⟨hpt, hlt⟩)
        refine h1.trans (mono ?_)
        rw [Finset.inter_eq_left.2 hsub]; exact Finset.subset_union_right
  -- generic y
  have hyp' : y ≠ p := hyp
  refine le_trans (mono (?_ : _ ⊆ Aset U X' p ∩ I.graph.Eij p y)) ?_
  · intro g hg
    obtain ⟨hgS, hgE⟩ := Finset.mem_inter.1 hg
    refine Finset.mem_inter.2 ⟨?_, hgE⟩
    simp only [Finset.mem_union, Finset.mem_sdiff] at hgS
    rcases hgS with ((⟨h, -⟩ | h) | h)
    · exact h
    · have hq : g ∈ I.graph.Eij p q := by rw [Eij_comm]; exact b_sub U q p h
      exact absurd hgE (Finset.disjoint_left.1 (Eij_disj (Ne.symm hyq)) hq)
    · exact absurd hgE (Finset.disjoint_left.1 (Eij_disj (Ne.symm hyt)) (a_sub U p t h))
  have h0' : X' p ∩ I.graph.Eij p y = ∅ := by
    rw [hX'p]
    exact Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left (a_sub U p q) (Eij_disj (Ne.symm hyq)))
  rw [Aset_inter U X' p y hyp, TE, Aset_inter U X p y hyp, if_pos h0',
    sd_eq (I.graph.Eij p y) (X' y), sd_eq (I.graph.Eij p y) (X y)]
  have hP : X y ∩ I.graph.Eij p y = U.a y p ∨ X y ∩ I.graph.Eij p y = U.b p y ∨
      X y ∩ I.graph.Eij p y = ∅ := by
    have := (hUn y).1 p (Ne.symm hyp); unfold Holds at this
    rw [Eij_comm I.graph y p] at this; exact this
  have hP' : X' y ∩ I.graph.Eij p y = U.a y p ∨ X' y ∩ I.graph.Eij p y = U.b p y ∨
      X' y ∩ I.graph.Eij p y = ∅ := by
    have := (hU' y).1 p (Ne.symm hyp); unfold Holds at this
    rw [Eij_comm I.graph y p] at this; exact this
  have hQ : X p ∩ I.graph.Eij p y = U.a p y ∨ X p ∩ I.graph.Eij p y = U.b y p ∨
      X p ∩ I.graph.Eij p y = ∅ := (hUn p).1 y hyp
  refine piece_abs (fun S T h => mono h) (a_sub U p y) (b_eq U p y)
    (by rw [b_eq U y p, Eij_comm]) (U.a_ge_b p y) (unit_le_a U (Or.inr (Or.inr (Or.inr rfl))))
    hP hP' hQ ?_ ?_
  · intro B hB h1
    have hBs : B = U.a p y ∨ B = U.b p y ∨ B = U.a y p ∨ B = U.b y p := by
      rcases hB with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    have hBE : B ⊆ I.graph.Eij p y := unit_sub U hBs
    have h2 := pres y hyp hyq B hBs (by
      obtain ⟨g, hgB, hgP⟩ := Finset.not_disjoint_iff.1 h1
      refine Finset.not_disjoint_iff.2 ⟨g, hgB, mem_allocated.2 ⟨y, ?_⟩⟩
      rw [← hXh y hyp hyq hyt] at hgP; exact (Finset.mem_inter.1 hgP).1)
    obtain ⟨g, hgB, hgA⟩ := Finset.not_disjoint_iff.1 h2
    obtain ⟨z, hz⟩ := mem_allocated.1 hgA
    refine Finset.not_disjoint_iff.2 ⟨g, hgB, ?_⟩
    rcases holder hO' (hBE hgB) hz with rfl | rfl
    · rw [hX'p] at hz
      exact absurd (a_sub U z q hz) (Finset.disjoint_left.1 (Eij_disj hyq) (hBE hgB))
    · exact Finset.mem_inter.2 ⟨hz, hBE hgB⟩
  · intro hQ0
    have hsub := amo_sub U (hamo p hpt) hQ0
    by_cases hr : Resents U X p y
    · right
      have hXy := hh.1.2.2.2 p y hr
      refine ⟨?_, Finset.nonempty_iff_ne_empty.2 (fun e => no_resent_empty U hO hUn hXy e hr)⟩
      rw [hXy]; exact Finset.inter_eq_left.2 (by rw [Eij_comm]; exact a_sub U y p)
    · left; rw [Finset.inter_eq_left.2 hsub]
      exact not_lt.1 (fun hlt => hr ⟨Ne.symm hyp, hlt⟩)

end F1d

end EFXMultigraph.GB

namespace EFXMultigraph.GB

open EFXMultigraph

section F1e

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {t p q : Fin n}

lemma g3_step (hI : I.Cancelable) (hpre : F1PreW U X q p t)
    (hprop : ∀ p' q', Resents U X p' q' → p' ≠ t → MostResents U X p' q' →
      I.v p' (Aset U X p' ∪ X p') ≤ I.v p' (U.a p' q'))
    {B : Finset (Fin m)} (hB : IsChoose U (f1Assign U X q p t) q B) :
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (f1Assign U X q p t) q B) q len Xs roots →
      len ≤ n) ∧
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (f1Assign U X q p t) q B) q len Xs roots →
      TreeHeightGtOne U (Xs len) (roots len) → ∃ X' j', BreakTreeStep U (Xs len) (roots len) X' j') ∧
    ∀ X' len, ReduceTreesRun U (Function.update (f1Assign U X q p t) q B) q X' len →
      [t, p, q].Nodup ∧ IsHeightOne U X' ∧ ¬ IsResented U X' t ∧
      (∀ x, x ≠ t → HoldsExactlyOneUnit U X' x) ∧
      X' t = U.a t p ∪ (Bset U t \ I.graph.Eij t p) ∧ I.v t (X t) < I.v t (X' t) ∧
      FP4 U X' p q ∧ FP5 U X' t p q := by
  obtain ⟨htp, hpq, hqt⟩ := pre_ne U hpre
  obtain ⟨hbasic, hqnr, hpath⟩ := Xq_basic U hI hpre hB
  set Xh := Function.update (f1Assign U X q p t) q B with hXh
  set H : Finset (Fin n) := insert t (insert p (resentedBy U X t)) with hHdef
  have hh0 : q ∉ H := by
    rw [hHdef, memH U]
    rintro (h | h | h)
    · exact hqt h
    · exact hpq h.symm
    · exact (Rt_val U hpre B h).2.2.1 rfl
  have hpH : p ∈ H := by rw [hHdef, memH U]; exact Or.inr (Or.inl rfl)
  have htH : t ∈ H := by rw [hHdef, memH U]; exact Or.inl rfl
  have hXp := Xq_p U hpre B
  have h43 := lemma_4_3g I hI U Xh hbasic H q hh0 p hpH (Xq_h1 U hpre B)
    ⟨Or.inl hXp.1, hXp.2⟩ hqnr (Xq_h4 U hpre hB)
  refine ⟨h43.2.1, fun len Xs roots hp hH => reduceTrees_progress_43g I hI U Xh hbasic H
    q hh0 p hpH (Xq_h1 U hpre B) ⟨Or.inl hXp.1, hXp.2⟩ hqnr (Xq_h4 U hpre hB) len Xs roots hp hH,
    fun X'' len hrun => ?_⟩
  have h43' := h43.2.2 X'' len hrun
  obtain ⟨hH1, hfix, hnr, hpres, hqnr''⟩ := lemma_4_6g I hI U Xh hbasic H q hh0 p hpH
    (Xq_h1 U hpre B) hXp ⟨hqnr, hpath⟩ (Xq_h4 U hpre hB) X'' len hrun
  have hXp'' : X'' p = U.a p q := (hfix p hpH).trans hXp.1
  have hXt'' : X'' t = U.a t p ∪ (Bset U t \ I.graph.Eij t p) := by
    rw [hfix t htH, hXh, Function.update_of_ne (Ne.symm hqt), Y_t]
  have hqbest : ∀ l, I.v q (U.a q l) ≤ I.v q (U.a q p) := by
    intro l
    by_cases hl : l = q
    · subst hl
      have : U.a l l = ∅ := Finset.subset_empty.1 ((a_sub U l l).trans (by rw [Eij_self]))
      rw [this]; exact v_empty_le _ _
    · rw [← Xq_eq U hpre]
      exact not_lt.1 (fun hlt => q_none U hpre l ⟨Ne.symm hl, hlt⟩)
  refine ⟨?_, hH1, hnr t htH htp (t_not_res U hI hpre hB), fun x hxt => ?_, hXt'', ?_,
    ⟨⟨hqnr'', fun w h => ?_, hXp'', hqbest⟩, fun C hC => ?_⟩, ?_⟩
  · simp [htp, hpq, Ne.symm hqt]
  · by_cases hxH : x ∈ H
    · rw [hHdef, memH U] at hxH
      rcases hxH with h | h | h
      · exact absurd h hxt
      · subst h; exact ⟨q, Ne.symm hpq, Or.inl hXp''⟩
      · obtain ⟨hx1, -, -, hx4⟩ := Rt_val U hpre B h
        have hxH' : x ∈ H := by rw [hHdef, memH U]; exact Or.inr (Or.inr h)
        exact ⟨t, Ne.symm hx1, Or.inl ((hfix x hxH').trans hx4)⟩
    · exact h43'.2.1 x hxH
  · rw [hXt'', ← Y_t (U := U) (X := X) (q := q)]
    exact t_improve U hI hpre
  · unfold Resents at h; rw [hXp''] at h
    exact absurd (pbest U hpre w) (not_le.2 h.2)
  · rcases unit_cases U hC q with h0 | ⟨k, -, hCk⟩
    · rw [v_of_disj h0]; exact v_empty_le _ _
    · exact (unit_le_a U hCk).trans (hqbest k)
  · refine fp5_main U hI hpre hprop (Xh := Xh) ?_ hH1.1.1 hH1.1.2.1 hXp''
      (fun y hyp hyq B hB => hpres p hpH y hyp hyq B hB)
    intro y hyp hyq hyt
    rw [hXh, Function.update_of_ne hyq, Y_o U hyt hyp hyq]
    split_ifs with hs
    · rw [Eij_comm I.graph p y]
      rw [Finset.disjoint_iff_inter_eq_empty.1
          (Finset.disjoint_of_subset_left (a_sub U y t) (Eij_disj htp)),
        Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hs (Eij_disj htp))]
    · rfl

end F1e

end EFXMultigraph.GB

theorem solution {n m : ℕ} (I : EFXMultigraph.MultigraphInstance n m) (hI : I.Cancelable)
    (U : EFXMultigraph.UnitBundles I) (X : EFXMultigraph.Alloc n m) (i j k : Fin n)
    (hH : EFXMultigraph.IsHeightOne U X) (hkj : k ≠ j) (hji : EFXMultigraph.MostResents U X j i)
    (hk : ¬ EFXMultigraph.IsResented U X k)
    (hlt : I.v k (X k) < I.v k (U.a k j ∪ EFXMultigraph.Dset U X k))
    (hposs : ¬ EFXMultigraph.Possesses I.graph X k j (U.a k j))
    (hone : ∀ x, x ≠ k → EFXMultigraph.HoldsAtMostOneUnit U X x)
    (hprop : ∀ p q, EFXMultigraph.Resents U X p q → p ≠ k → EFXMultigraph.MostResents U X p q →
      I.v p (EFXMultigraph.Aset U X p ∪ X p) ≤ I.v p (U.a p q))
    (B : Finset (Fin m)) (hB : EFXMultigraph.IsChoose U (EFXMultigraph.f1Assign U X i j k) i B) :
    (∀ len Xs roots, EFXMultigraph.ReduceTreesPrefix U
        (Function.update (EFXMultigraph.f1Assign U X i j k) i B) i len Xs roots → len ≤ n) ∧
    (∀ len Xs roots, EFXMultigraph.ReduceTreesPrefix U
        (Function.update (EFXMultigraph.f1Assign U X i j k) i B) i len Xs roots →
      EFXMultigraph.TreeHeightGtOne U (Xs len) (roots len) →
        ∃ X' j', EFXMultigraph.BreakTreeStep U (Xs len) (roots len) X' j') ∧
    ∀ X' len, EFXMultigraph.ReduceTreesRun U
        (Function.update (EFXMultigraph.f1Assign U X i j k) i B) i X' len →
      [k, j, i].Nodup ∧ EFXMultigraph.IsHeightOne U X' ∧ ¬ EFXMultigraph.IsResented U X' k ∧
      (∀ x, x ≠ k → EFXMultigraph.HoldsExactlyOneUnit U X' x) ∧
      X' k = U.a k j ∪ (EFXMultigraph.Bset U k \ I.graph.Eij k j) ∧ I.v k (X k) < I.v k (X' k) ∧
      EFXMultigraph.FP4 U X' j i ∧ EFXMultigraph.FP5 U X' k j i :=
  EFXMultigraph.GB.g3_step U hI ⟨hH, hkj, hji.1, hk, hlt, hposs, hone, hji⟩ hprop hB
