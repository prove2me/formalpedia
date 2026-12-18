-- Prove2me | solution 1 for EFXMultigraph.lemma_7_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:41:01.345605+00:00
-- url     : https://prove2.me/submissions/6c34d4fb-b02d-42a6-a13b-72fc36d0dec0

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_c1.hex_7c.Thm_EFXMultigraph_lemma_5_4
import Theorems.hex_35.hex_81.Thm_EFXMultigraph_lemma_5_6
import Theorems.hex_06.hex_2f.Thm_EFXMultigraph_lemma_6_1
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1
import Theorems.hex_3c.hex_b1.Thm_EFXMultigraph_observation_2_12

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S7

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

end EFXMultigraph.S7
namespace EFXMultigraph.S7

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

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section Dump1

variable {n m : ℕ}

/-- `x` is resented according to the relation `rs`. -/
def rho (rs : Fin n → Fin n → Prop) (x : Fin n) : Prop := ∃ p, rs p x

/-- The resenter of `x` (if any) according to `rs`. -/
noncomputable def resOf (rs : Fin n → Fin n → Prop) (x : Fin n) : Fin n :=
  if h : ∃ p, rs p x then Classical.choose h else x

lemma resOf_spec {rs : Fin n → Fin n → Prop} {x : Fin n} (h : rho rs x) : rs (resOf rs x) x := by
  unfold resOf; rw [dif_pos (show ∃ p, rs p x from h)]; exact Classical.choose_spec h

/-- The dumping rule for the pair `(u, w)`: the bundle `A`, its receiver `x`, and the receiver `y`
of the complementary bundle `E_{u,w} \ A`. -/
noncomputable def drule (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (s t : Fin n) (rs : Fin n → Fin n → Prop) (zf : Fin n → Fin n → Fin n) (u w : Fin n) :
    Finset (Fin m) × Fin n × Fin n :=
  if ¬ rho rs u ∧ ¬ rho rs w then
    if (u = s ∧ w = t) ∨ (u = t ∧ w = s) then (X s, s, t)
    else if w = s then (a u s, u, s)
    else if u = s then (a w s, w, s)
    else if (X u ∩ Γ.Eij u w = b w u ∧ (b w u).Nonempty) ∨
        (X w ∩ Γ.Eij u w = a w u ∧ (a w u).Nonempty) then (a w u, w, u)
    else (a u w, u, w)
  else if ¬ rho rs u ∧ rho rs w then
    if resOf rs w = u then (a w u, w, u)
    else (a u w, u, if u = s ∨ u = t then resOf rs w else s)
  else if rho rs u ∧ ¬ rho rs w then
    if resOf rs u = w then (a u w, u, w)
    else (a w u, w, if w = s ∨ w = t then resOf rs u else s)
  else if resOf rs u = resOf rs w then (a u w, resOf rs u, s)
  else (a u w, s, zf u w)

/-- The owner of a good in the dumping phase. -/
noncomputable def downer (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (s t : Fin n) (rs : Fin n → Fin n → Prop) (zf : Fin n → Fin n → Fin n) (g : Fin m) : Fin n :=
  Sym2.lift ⟨fun u w =>
    if g ∈ (drule Γ a b X s t rs zf (min u w) (max u w)).1 then
      (drule Γ a b X s t rs zf (min u w) (max u w)).2.1
    else (drule Γ a b X s t rs zf (min u w) (max u w)).2.2,
    fun u w => by simp only [min_comm, max_comm]⟩ (Γ.ends g)

/-- The allocation produced by the dumping phase. -/
noncomputable def dumpAlloc (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (s t : Fin n) (rs : Fin n → Fin n → Prop) (zf : Fin n → Fin n → Fin n) :
    Alloc n m :=
  fun x => Finset.univ.filter fun g => downer Γ a b X s t rs zf g = x

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (s t : Fin n) (rs : Fin n → Fin n → Prop) (zf : Fin n → Fin n → Fin n)

lemma dumpAlloc_alloc : IsAllocation (dumpAlloc Γ a b X s t rs zf) := by
  intro x y hxy
  show Disjoint _ _
  rw [Finset.disjoint_left]; intro g h1 h2
  simp only [dumpAlloc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hxy (h1.symm.trans h2)

lemma dumpAlloc_complete : IsComplete (dumpAlloc Γ a b X s t rs zf) := by
  unfold IsComplete; ext g
  simp only [Finset.mem_univ, iff_true]
  rw [mem_allocated]
  exact ⟨downer Γ a b X s t rs zf g, by simp [dumpAlloc]⟩

lemma mem_dumpAlloc {x : Fin n} {g : Fin m} :
    g ∈ dumpAlloc Γ a b X s t rs zf x ↔ downer Γ a b X s t rs zf g = x := by
  simp [dumpAlloc]

lemma downer_of_mem {u w : Fin n} {g : Fin m} (hg : g ∈ Γ.Eij u w) :
    downer Γ a b X s t rs zf g =
      if g ∈ (drule Γ a b X s t rs zf (min u w) (max u w)).1 then
        (drule Γ a b X s t rs zf (min u w) (max u w)).2.1
      else (drule Γ a b X s t rs zf (min u w) (max u w)).2.2 := by
  rw [mem_Eij] at hg
  simp only [downer, hg, Sym2.lift_mk]

lemma minmax (u w : Fin n) : (min u w = u ∧ max u w = w) ∨ (min u w = w ∧ max u w = u) := by
  rcases le_total u w with h | h
  · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
  · exact Or.inr ⟨min_eq_right h, max_eq_left h⟩

/-- The pieces of `E_{u,w}` received by each agent. -/
lemma dump_inter {u w : Fin n} {A : Finset (Fin m)} {x y : Fin n}
    (hr : drule Γ a b X s t rs zf (min u w) (max u w) = (A, x, y)) (hxy : x ≠ y) (l : Fin n) :
    dumpAlloc Γ a b X s t rs zf l ∩ Γ.Eij u w =
      if l = x then A ∩ Γ.Eij u w else if l = y then Γ.Eij u w \ A else ∅ := by
  ext g
  simp only [Finset.mem_inter, mem_dumpAlloc]
  constructor
  · rintro ⟨h1, h2⟩
    rw [downer_of_mem Γ a b X s t rs zf h2, hr] at h1
    simp only at h1
    by_cases hgA : g ∈ A
    · rw [if_pos hgA] at h1; subst h1; rw [if_pos rfl]; exact Finset.mem_inter.2 ⟨hgA, h2⟩
    · rw [if_neg hgA] at h1; subst h1; rw [if_neg (Ne.symm hxy), if_pos rfl]
      exact Finset.mem_sdiff.2 ⟨h2, hgA⟩
  · intro h
    split_ifs at h with h3 h4
    · obtain ⟨h5, h6⟩ := Finset.mem_inter.1 h
      refine ⟨?_, h6⟩
      rw [downer_of_mem Γ a b X s t rs zf h6, hr]; simp [h5, h3]
    · obtain ⟨h5, h6⟩ := Finset.mem_sdiff.1 h
      refine ⟨?_, h5⟩
      rw [downer_of_mem Γ a b X s t rs zf h5, hr]; simp [h6, h4]
    · simp at h

/-! The rule in each case, for an ordered pair `(u, w)`. -/

lemma dr_RRst {u w : Fin n} (hu : ¬ rho rs u) (hw : ¬ rho rs w)
    (h : (u = s ∧ w = t) ∨ (u = t ∧ w = s)) : drule Γ a b X s t rs zf u w = (X s, s, t) := by
  simp only [drule, if_pos (And.intro hu hw), if_pos h]

lemma dr_RRs1 {u w : Fin n} (hu : ¬ rho rs u) (hw : ¬ rho rs w) (hws : w = s) (hut : u ≠ t)
    (hus : u ≠ s) : drule Γ a b X s t rs zf u w = (a u s, u, s) := by
  have h : ¬ ((u = s ∧ w = t) ∨ (u = t ∧ w = s)) := by tauto
  simp only [drule, if_pos (And.intro hu hw), if_neg h, if_pos hws]

lemma dr_RRs2 {u w : Fin n} (hu : ¬ rho rs u) (hw : ¬ rho rs w) (hus : u = s) (hwt : w ≠ t)
    (hws : w ≠ s) : drule Γ a b X s t rs zf u w = (a w s, w, s) := by
  have h : ¬ ((u = s ∧ w = t) ∨ (u = t ∧ w = s)) := by tauto
  simp only [drule, if_pos (And.intro hu hw), if_neg h, if_neg hws, if_pos hus]

lemma dr_RR {u w : Fin n} (hu : ¬ rho rs u) (hw : ¬ rho rs w) (hus : u ≠ s) (hws : w ≠ s) :
    drule Γ a b X s t rs zf u w =
      if (X u ∩ Γ.Eij u w = b w u ∧ (b w u).Nonempty) ∨
        (X w ∩ Γ.Eij u w = a w u ∧ (a w u).Nonempty) then (a w u, w, u) else (a u w, u, w) := by
  have h : ¬ ((u = s ∧ w = t) ∨ (u = t ∧ w = s)) := by tauto
  simp only [drule, if_pos (And.intro hu hw), if_neg h, if_neg hws, if_neg hus]

lemma dr_Rr {u w : Fin n} (hu : ¬ rho rs u) (hw : rho rs w) :
    drule Γ a b X s t rs zf u w =
      if resOf rs w = u then (a w u, w, u)
      else (a u w, u, if u = s ∨ u = t then resOf rs w else s) := by
  have h1 : ¬ (¬ rho rs u ∧ ¬ rho rs w) := by tauto
  simp only [drule, if_neg h1, if_pos (And.intro hu hw)]

lemma dr_rR {u w : Fin n} (hu : rho rs u) (hw : ¬ rho rs w) :
    drule Γ a b X s t rs zf u w =
      if resOf rs u = w then (a u w, u, w)
      else (a w u, w, if w = s ∨ w = t then resOf rs u else s) := by
  have h1 : ¬ (¬ rho rs u ∧ ¬ rho rs w) := by tauto
  have h2 : ¬ (¬ rho rs u ∧ rho rs w) := by tauto
  simp only [drule, if_neg h1, if_neg h2, if_pos (And.intro hu hw)]

lemma dr_rr {u w : Fin n} (hu : rho rs u) (hw : rho rs w) :
    drule Γ a b X s t rs zf u w =
      if resOf rs u = resOf rs w then (a u w, resOf rs u, s) else (a u w, s, zf u w) := by
  have h1 : ¬ (¬ rho rs u ∧ ¬ rho rs w) := by tauto
  have h2 : ¬ (¬ rho rs u ∧ rho rs w) := by tauto
  have h3 : ¬ (rho rs u ∧ ¬ rho rs w) := by tauto
  simp only [drule, if_neg h1, if_neg h2, if_neg h3]

end Dump1

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section Dump2

variable {n m : ℕ}

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
  (s t : Fin n) (rs : Fin n → Fin n → Prop) (zf : Fin n → Fin n → Fin n)

/-! Unordered versions of the rule. -/

lemma ur_st {u w : Fin n} (hu : ¬ rho rs u) (hw : ¬ rho rs w)
    (h : (u = s ∧ w = t) ∨ (u = t ∧ w = s)) :
    drule Γ a b X s t rs zf (min u w) (max u w) = (X s, s, t) := by
  rcases minmax u w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact dr_RRst Γ a b X s t rs zf hu hw h
  · exact dr_RRst Γ a b X s t rs zf hw hu (by tauto)

lemma ur_s {u w p : Fin n} (hp : ¬ rho rs p) (hs : ¬ rho rs s) (hps : p ≠ s) (hpt : p ≠ t)
    (h : (u = p ∧ w = s) ∨ (u = s ∧ w = p)) :
    drule Γ a b X s t rs zf (min u w) (max u w) = (a p s, p, s) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases minmax u w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact dr_RRs1 Γ a b X _ t rs zf hp hs rfl hpt hps
  · exact dr_RRs2 Γ a b X _ t rs zf hs hp rfl hpt hps
  · exact dr_RRs2 Γ a b X _ t rs zf hs hp rfl hpt hps
  · exact dr_RRs1 Γ a b X _ t rs zf hp hs rfl hpt hps

lemma ur_RR {u w : Fin n} (hu : ¬ rho rs u) (hw : ¬ rho rs w) (hus : u ≠ s) (hws : w ≠ s) :
    ∃ x y, ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) ∧
      drule Γ a b X s t rs zf (min u w) (max u w) = (a x y, x, y) ∧
      ((X y ∩ Γ.Eij x y = b x y ∧ (b x y).Nonempty) ∨ (X x ∩ Γ.Eij x y = a x y ∧ (a x y).Nonempty) ∨
        (¬ (X x ∩ Γ.Eij x y = b y x ∧ (b y x).Nonempty) ∧
          ¬ (X y ∩ Γ.Eij x y = a y x ∧ (a y x).Nonempty))) := by
  have key : ∀ u w, ¬ rho rs u → ¬ rho rs w → u ≠ s → w ≠ s →
      ∃ x y, ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) ∧
      drule Γ a b X s t rs zf u w = (a x y, x, y) ∧
      ((X y ∩ Γ.Eij x y = b x y ∧ (b x y).Nonempty) ∨ (X x ∩ Γ.Eij x y = a x y ∧ (a x y).Nonempty) ∨
        (¬ (X x ∩ Γ.Eij x y = b y x ∧ (b y x).Nonempty) ∧
          ¬ (X y ∩ Γ.Eij x y = a y x ∧ (a y x).Nonempty))) := by
    intro u w hu hw hus hws
    rw [dr_RR Γ a b X s t rs zf hu hw hus hws]
    split_ifs with hP
    · refine ⟨w, u, Or.inr ⟨rfl, rfl⟩, rfl, ?_⟩
      rw [Eij_comm Γ w u]
      rcases hP with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · refine ⟨u, w, Or.inl ⟨rfl, rfl⟩, rfl, Or.inr (Or.inr ?_)⟩
      exact ⟨fun h => hP (Or.inl h), fun h => hP (Or.inr h)⟩
  rcases minmax u w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact key u w hu hw hus hws
  · obtain ⟨x, y, hxy, h⟩ := key w u hw hu hws hus
    exact ⟨x, y, by tauto, h⟩

lemma ur_Rr {u w p q : Fin n} (hp : ¬ rho rs p) (hq : rho rs q)
    (h : (u = p ∧ w = q) ∨ (u = q ∧ w = p)) :
    drule Γ a b X s t rs zf (min u w) (max u w) =
      if resOf rs q = p then (a q p, q, p)
      else (a p q, p, if p = s ∨ p = t then resOf rs q else s) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases minmax u w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact dr_Rr Γ a b X s t rs zf hp hq
  · exact dr_rR Γ a b X s t rs zf hq hp
  · exact dr_rR Γ a b X s t rs zf hq hp
  · exact dr_Rr Γ a b X s t rs zf hp hq

lemma ur_rr {u w : Fin n} (hu : rho rs u) (hw : rho rs w) :
    ∃ x y, ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) ∧
      drule Γ a b X s t rs zf (min u w) (max u w) =
        if resOf rs x = resOf rs y then (a x y, resOf rs x, s) else (a x y, s, zf x y) := by
  rcases minmax u w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact ⟨u, w, Or.inl ⟨rfl, rfl⟩, dr_rr Γ a b X s t rs zf hu hw⟩
  · exact ⟨w, u, Or.inr ⟨rfl, rfl⟩, dr_rr Γ a b X s t rs zf hw hu⟩

end Dump2

section Dump3

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

/-- The context of the dumping phase of Lemma 7.4. -/
def DCtx (X : Alloc n m) (s t : Fin n) (rs : Fin n → Fin n → Prop) (zf : Fin n → Fin n → Fin n) :
    Prop :=
  DumpingProperties U X ∧ IsSupportPair U X s t ∧ (∀ y, ¬ Resents U X s y) ∧
    (∀ x y, rs x y ↔ Resents U X x y) ∧
    ∀ u w, IsResented U X u → IsResented U X w → resOf rs u ≠ resOf rs w →
      (zf u w = resOf rs u ∧ I.v w (Dset U X w ∪ U.a w (resOf rs u)) ≤ I.v w (X w)) ∨
      (zf u w = resOf rs w ∧ I.v u (Dset U X u ∪ U.a u (resOf rs w)) ≤ I.v u (X u))

def PartOf (u w : Fin n) (A B : Finset (Fin m)) : Prop :=
  (A = U.a u w ∧ B = U.b u w) ∨ (A = U.a w u ∧ B = U.b w u)

variable {X : Alloc n m} {s t : Fin n} {rs : Fin n → Fin n → Prop} {zf : Fin n → Fin n → Fin n}

lemma rho_iff (hc : DCtx U X s t rs zf) (x : Fin n) : rho rs x ↔ IsResented U X x := by
  unfold rho IsResented; simp only [hc.2.2.2.1]

lemma res_spec (hc : DCtx U X s t rs zf) {x : Fin n} (hx : IsResented U X x) :
    Resents U X (resOf rs x) x :=
  (hc.2.2.2.1 _ _).1 (resOf_spec ((rho_iff U hc x).2 hx))

lemma res_eq (hI : I.Cancelable) (hc : DCtx U X s t rs zf) {x y : Fin n} (h : Resents U X y x) :
    resOf rs x = y :=
  observation_2_12 I hI U X hc.1.1.1 x _ _ (res_spec U hc ⟨y, h⟩) h

lemma res_ne_s (hc : DCtx U X s t rs zf) {x : Fin n} (hx : IsResented U X x) :
    resOf rs x ≠ s := fun e => hc.2.2.1 x (e ▸ res_spec U hc hx)

lemma Eij_sdiff_a (u w : Fin n) : I.graph.Eij u w \ U.a u w = U.b u w := (b_eq U u w).symm

lemma Eij_sdiff_a' (u w : Fin n) : I.graph.Eij u w \ U.a w u = U.b w u := by
  rw [Eij_comm]; exact (b_eq U w u).symm

/-- Every pair uses one partition, given to two different agents. -/
lemma pair_ok (hc : DCtx U X s t rs zf) {u w : Fin n} (huw : u ≠ w) :
    ∃ A x y, drule I.graph U.a U.b X s t rs zf (min u w) (max u w) = (A, x, y) ∧ x ≠ y ∧
      ∃ A' B', PartOf U u w A' B' ∧ ((A = A' ∧ I.graph.Eij u w \ A = B') ∨
        (A = B' ∧ I.graph.Eij u w \ A = A')) := by
  obtain ⟨hDP, ⟨hst, hsnr, htnr, hXs⟩, hsnone, hrs, hzf⟩ := hc
  have hc' : DCtx U X s t rs zf := ⟨hDP, ⟨hst, hsnr, htnr, hXs⟩, hsnone, hrs, hzf⟩
  have hsr : ¬ rho rs s := fun h => hsnr ((rho_iff U hc' s).1 h)
  have htr : ¬ rho rs t := fun h => htnr ((rho_iff U hc' t).1 h)
  -- generic: a bundle `a x y` with `{x, y} = {u, w}`
  have gen_a : ∀ x y, ((x = u ∧ y = w) ∨ (x = w ∧ y = u)) →
      ∃ A' B', PartOf U u w A' B' ∧ ((U.a x y = A' ∧ I.graph.Eij u w \ U.a x y = B') ∨
        (U.a x y = B' ∧ I.graph.Eij u w \ U.a x y = A')) := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, Eij_sdiff_a U x y⟩⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, Eij_sdiff_a' U _ _⟩⟩
  by_cases hu : rho rs u <;> by_cases hw : rho rs w
  · obtain ⟨x, y, hxy, hr⟩ := ur_rr I.graph U.a U.b X s t rs zf hu hw
    have hx : IsResented U X x := (rho_iff U hc' x).1 (by rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption)
    have hy : IsResented U X y := (rho_iff U hc' y).1 (by rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption)
    rw [hr]
    split_ifs with he
    · exact ⟨_, _, _, rfl, res_ne_s U hc' hx, gen_a x y hxy⟩
    · refine ⟨_, _, _, rfl, ?_, gen_a x y hxy⟩
      rcases hzf x y hx hy he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
      · exact (res_ne_s U hc' hx).symm
      · exact (res_ne_s U hc' hy).symm
  · rw [ur_Rr I.graph U.a U.b X s t rs zf hw hu (Or.inr ⟨rfl, rfl⟩)]
    split_ifs with h1 h2
    · exact ⟨_, _, _, rfl, fun e => huw e, gen_a u w (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨_, _, _, rfl, Ne.symm h1, gen_a w u (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨_, _, _, rfl, fun e => h2 (Or.inl e), gen_a w u (Or.inr ⟨rfl, rfl⟩)⟩
  · rw [ur_Rr I.graph U.a U.b X s t rs zf hu hw (Or.inl ⟨rfl, rfl⟩)]
    split_ifs with h1 h2
    · exact ⟨_, _, _, rfl, fun e => huw e.symm, gen_a w u (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨_, _, _, rfl, Ne.symm h1, gen_a u w (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨_, _, _, rfl, fun e => h2 (Or.inl e), gen_a u w (Or.inl ⟨rfl, rfl⟩)⟩
  · by_cases hst' : (u = s ∧ w = t) ∨ (u = t ∧ w = s)
    · rw [ur_st I.graph U.a U.b X s t rs zf hu hw hst']
      refine ⟨_, _, _, rfl, hst, ?_⟩
      rcases hst' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hXs with h | h
        · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨h, by rw [h]; exact Eij_sdiff_a U u w⟩⟩
        · refine ⟨_, _, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨h, ?_⟩⟩
          rw [h, Eij_comm, a_eq]
      · rcases hXs with h | h
        · refine ⟨_, _, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨h, ?_⟩⟩
          rw [h]; exact Eij_sdiff_a' U _ _
        · refine ⟨_, _, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨h, ?_⟩⟩
          rw [h, a_eq]
    by_cases hws : w = s
    · subst hws
      have hut : u ≠ t := fun e => hst' (Or.inr ⟨e, rfl⟩)
      rw [ur_s I.graph U.a U.b X w t rs zf hu hw huw hut (Or.inl ⟨rfl, rfl⟩)]
      exact ⟨_, _, _, rfl, huw, gen_a u w (Or.inl ⟨rfl, rfl⟩)⟩
    by_cases hus : u = s
    · subst hus
      have hwt : w ≠ t := fun e => hst' (Or.inl ⟨rfl, e⟩)
      rw [ur_s I.graph U.a U.b X u t rs zf hw hu hws hwt (Or.inr ⟨rfl, rfl⟩)]
      exact ⟨_, _, _, rfl, Ne.symm huw, gen_a w u (Or.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨x, y, hxy, hr, -⟩ := ur_RR I.graph U.a U.b X s t rs zf hu hw hus hws
    rw [hr]
    refine ⟨_, _, _, rfl, ?_, gen_a x y hxy⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huw
    · exact Ne.symm huw

end Dump3

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section Dump4

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t : Fin n} {rs : Fin n → Fin n → Prop} {zf : Fin n → Fin n → Fin n}

lemma res_root (hc : DCtx U X s t rs zf) {x : Fin n} (hx : IsResented U X x) :
    ¬ IsResented U X (resOf rs x) := fun ⟨z, hz⟩ => hc.1.1.2 z _ x hz (res_spec U hc hx)

lemma rr_root (hc : DCtx U X s t rs zf) {x : Fin n} (h : rho rs x) : IsResented U X x :=
  (rho_iff U hc x).1 h

lemma nrr_root (hc : DCtx U X s t rs zf) {x : Fin n} (h : ¬ rho rs x) : ¬ IsResented U X x :=
  fun h' => h ((rho_iff U hc x).2 h')

/-- The goods of the pair `(u, w)` received by each agent. -/
lemma inter_of (hc : DCtx U X s t rs zf) {u w : Fin n} (huw : u ≠ w) {A : Finset (Fin m)}
    {x y : Fin n} (hr : drule I.graph U.a U.b X s t rs zf (min u w) (max u w) = (A, x, y))
    (l : Fin n) :
    dumpAlloc I.graph U.a U.b X s t rs zf l ∩ I.graph.Eij u w =
      if l = x then A else if l = y then I.graph.Eij u w \ A else ∅ := by
  obtain ⟨A2, x2, y2, hr2, hxy, A', B', hpart, -⟩ := pair_ok U hc huw
  rw [hr] at hr2
  simp only [Prod.mk.injEq] at hr2
  obtain ⟨rfl, rfl, rfl⟩ := hr2
  rw [dump_inter I.graph U.a U.b X s t rs zf hr hxy l]
  have hA : A ⊆ I.graph.Eij u w := by
    obtain ⟨A3, x3, y3, hr3, -, A'', B'', hp'', hc''⟩ := pair_ok U hc huw
    rw [hr] at hr3; simp only [Prod.mk.injEq] at hr3; obtain ⟨rfl, -, -⟩ := hr3
    have hsub : A'' ⊆ I.graph.Eij u w ∧ B'' ⊆ I.graph.Eij u w := by
      rcases hp'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a_sub U u w, b_sub U u w⟩
      · rw [Eij_comm]; exact ⟨a_sub U w u, b_sub U w u⟩
    rcases hc'' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hsub.1
    · exact hsub.2
  rw [Finset.inter_eq_left.2 hA]

/-- Receivers are non-resented, except a resented agent keeping her own bundle. -/
lemma recipient_root (hc : DCtx U X s t rs zf) {u w : Fin n} (huw : u ≠ w)
    {A : Finset (Fin m)} {x y : Fin n}
    (hr : drule I.graph U.a U.b X s t rs zf (min u w) (max u w) = (A, x, y)) :
    ¬ IsResented U X y ∧ (¬ IsResented U X x ∨ (IsResented U X x ∧ A = X x)) := by
  have hc' := hc
  obtain ⟨hDP, ⟨hst, hsnr, htnr, hXs⟩, hsnone, hrs, hzf⟩ := hc
  by_cases hu : rho rs u <;> by_cases hw : rho rs w
  · obtain ⟨x', y', hxy, hr'⟩ := ur_rr I.graph U.a U.b X s t rs zf hu hw
    have hx : IsResented U X x' := rr_root U hc' (by rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption)
    have hy : IsResented U X y' := rr_root U hc' (by rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption)
    rw [hr] at hr'
    split_ifs at hr' with he <;> simp only [Prod.mk.injEq] at hr' <;> obtain ⟨-, rfl, rfl⟩ := hr'
    · exact ⟨hsnr, Or.inl (res_root U hc' hx)⟩
    · refine ⟨?_, Or.inl hsnr⟩
      rcases hzf x' y' hx hy he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
      · exact res_root U hc' hx
      · exact res_root U hc' hy
  · rw [ur_Rr I.graph U.a U.b X s t rs zf hw hu (Or.inr ⟨rfl, rfl⟩)] at hr
    have hq := rr_root U hc' hu
    have hp := nrr_root U hc' hw
    split_ifs at hr with h1 h2 <;> simp only [Prod.mk.injEq] at hr <;> obtain ⟨rfl, rfl, rfl⟩ := hr
    · refine ⟨hp, Or.inr ⟨hq, ?_⟩⟩
      rw [(hDP.2 _ _ (h1 ▸ res_spec U hc' hq)).1]
    · exact ⟨res_root U hc' hq, Or.inl hp⟩
    · exact ⟨hsnr, Or.inl hp⟩
  · rw [ur_Rr I.graph U.a U.b X s t rs zf hu hw (Or.inl ⟨rfl, rfl⟩)] at hr
    have hq := rr_root U hc' hw
    have hp := nrr_root U hc' hu
    split_ifs at hr with h1 h2 <;> simp only [Prod.mk.injEq] at hr <;> obtain ⟨rfl, rfl, rfl⟩ := hr
    · refine ⟨hp, Or.inr ⟨hq, ?_⟩⟩
      rw [(hDP.2 _ _ (h1 ▸ res_spec U hc' hq)).1]
    · exact ⟨res_root U hc' hq, Or.inl hp⟩
    · exact ⟨hsnr, Or.inl hp⟩
  · have hpu := nrr_root U hc' hu
    have hpw := nrr_root U hc' hw
    by_cases hst' : (u = s ∧ w = t) ∨ (u = t ∧ w = s)
    · rw [ur_st I.graph U.a U.b X s t rs zf hu hw hst'] at hr
      simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl, rfl⟩ := hr
      exact ⟨htnr, Or.inl hsnr⟩
    by_cases hws : w = s
    · subst hws
      rw [ur_s I.graph U.a U.b X w t rs zf hu hw huw (fun e => hst' (Or.inr ⟨e, rfl⟩))
        (Or.inl ⟨rfl, rfl⟩)] at hr
      simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl, rfl⟩ := hr
      exact ⟨hpw, Or.inl hpu⟩
    by_cases hus : u = s
    · subst hus
      rw [ur_s I.graph U.a U.b X u t rs zf hw hu hws (fun e => hst' (Or.inl ⟨rfl, e⟩))
        (Or.inr ⟨rfl, rfl⟩)] at hr
      simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl, rfl⟩ := hr
      exact ⟨hpu, Or.inl hpw⟩
    obtain ⟨x', y', hxy, hr', -⟩ := ur_RR I.graph U.a U.b X s t rs zf hu hw hus hws
    rw [hr] at hr'; simp only [Prod.mk.injEq] at hr'; obtain ⟨-, rfl, rfl⟩ := hr'
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hpw, Or.inl hpu⟩
    · exact ⟨hpu, Or.inl hpw⟩

lemma ends_split {g : Fin m} {i : Fin n} (hg : g ∈ I.graph.E i) :
    ∃ w, w ≠ i ∧ g ∈ I.graph.Eij i w := by
  rw [mem_E] at hg
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hg
  refine ⟨w, ?_, by rw [mem_Eij]; exact hw⟩
  rintro rfl
  exact I.graph.loopless g (hw ▸ Sym2.mk_isDiag_iff.2 rfl)

lemma sub_sdiff_of_disj {S T E : Finset (Fin m)} (h1 : S ⊆ E) (h2 : Disjoint S T) : S ⊆ E \ T :=
  fun g hg => Finset.mem_sdiff.2 ⟨h1 hg, Finset.disjoint_left.1 h2 hg⟩

/-- Root–root pairs not involving `s`: both keep what they held. -/
lemma keep_RR (hc : DCtx U X s t rs zf) {u w : Fin n} (huw : u ≠ w) (hu : ¬ rho rs u)
    (hw : ¬ rho rs w) (hus : u ≠ s) (hws : w ≠ s) :
    X u ∩ I.graph.Eij u w ⊆ dumpAlloc I.graph U.a U.b X s t rs zf u ∧
      X w ∩ I.graph.Eij u w ⊆ dumpAlloc I.graph U.a U.b X s t rs zf w := by
  obtain ⟨⟨⟨hO, hUn, hF, h4⟩, hh⟩, _⟩ := hc.1
  obtain ⟨x, y, hxy, hr, hC⟩ := ur_RR I.graph U.a U.b X s t rs zf hu hw hus hws
  have hxy' : x ≠ y := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huw
    · exact Ne.symm huw
  have hE : I.graph.Eij u w = I.graph.Eij x y := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Eij_comm _ _ _
  have hix := inter_of U hc huw hr x
  have hiy := inter_of U hc huw hr y
  rw [if_pos rfl] at hix
  rw [if_neg (Ne.symm hxy'), if_pos rfl] at hiy
  rw [hE] at hix hiy ⊢
  -- the holdings of `x` and `y` in `E_{x,y}`
  have hx := (hUn x).1 y (Ne.symm hxy')
  have hy := (hUn y).1 x hxy'
  unfold Holds at hx hy
  rw [Eij_comm I.graph y x] at hy
  have hdisj : Disjoint (X x ∩ I.graph.Eij x y) (X y ∩ I.graph.Eij x y) :=
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (hO.1 hxy'))
  have hbE : U.b y x ⊆ I.graph.Eij x y := by rw [Eij_comm]; exact b_sub U y x
  have haE : U.a y x ⊆ I.graph.Eij x y := by rw [Eij_comm]; exact a_sub U y x
  have key1 : X x ∩ I.graph.Eij x y ⊆ U.a x y := by
    rcases hx with h | h | h
    · rw [h]
    · rw [h]
      by_cases hne : (U.b y x).Nonempty
      · rcases hC with h1 | h1 | h1
        · rw [a_eq U x y]; refine sub_sdiff_of_disj hbE ?_
          rw [← h, ← h1.1]; exact hdisj
        · rw [← h]; rw [h1.1]
        · exact absurd ⟨h, hne⟩ h1.1
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; exact Finset.empty_subset _
    · rw [h]; exact Finset.empty_subset _
  have key2 : X y ∩ I.graph.Eij x y ⊆ U.b x y := by
    rcases hy with h | h | h
    · rw [h]
      by_cases hne : (U.a y x).Nonempty
      · rcases hC with h1 | h1 | h1
        · rw [← h, h1.1]
        · rw [b_eq U x y]; refine sub_sdiff_of_disj haE ?_
          rw [← h, ← h1.1]; exact hdisj.symm
        · exact absurd ⟨h, hne⟩ h1.2
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; exact Finset.empty_subset _
    · rw [h]
    · rw [h]; exact Finset.empty_subset _
  have hx' : X x ∩ I.graph.Eij x y ⊆ dumpAlloc I.graph U.a U.b X s t rs zf x := fun g hg =>
    (Finset.mem_inter.1 (by rw [hix]; exact key1 hg :
      g ∈ dumpAlloc I.graph U.a U.b X s t rs zf x ∩ I.graph.Eij x y)).1
  have hy' : X y ∩ I.graph.Eij x y ⊆ dumpAlloc I.graph U.a U.b X s t rs zf y := fun g hg =>
    (Finset.mem_inter.1 (by rw [hiy, ← b_eq]; exact key2 hg :
      g ∈ dumpAlloc I.graph U.a U.b X s t rs zf y ∩ I.graph.Eij x y)).1
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx', hy'⟩
  · exact ⟨hy', hx'⟩

end Dump4

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section Dump5

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t : Fin n} {rs : Fin n → Fin n → Prop} {zf : Fin n → Fin n → Fin n}

lemma mem_D_iff {u w : Fin n} {g : Fin m} (hg : g ∈ I.graph.Eij u w) {A : Finset (Fin m)}
    {x y : Fin n} (hr : drule I.graph U.a U.b X s t rs zf (min u w) (max u w) = (A, x, y))
    (l : Fin n) :
    g ∈ dumpAlloc I.graph U.a U.b X s t rs zf l ↔ (if g ∈ A then x else y) = l := by
  rw [mem_dumpAlloc, downer_of_mem I.graph U.a U.b X s t rs zf hg, hr]

lemma ends_pair (g : Fin m) : ∃ u w, u ≠ w ∧ g ∈ I.graph.Eij u w := by
  obtain ⟨⟨u, w⟩, h⟩ := Quot.exists_rep (I.graph.ends g)
  refine ⟨u, w, ?_, by rw [mem_Eij]; exact h.symm⟩
  rintro rfl
  exact I.graph.loopless g (h ▸ Sym2.mk_isDiag_iff.2 rfl)

lemma roots_xy (hc : DCtx U X s t rs zf) {u w : Fin n} (huw : u ≠ w) (hu : ¬ rho rs u)
    (hw : ¬ rho rs w) {A : Finset (Fin m)} {x y : Fin n}
    (hr : drule I.graph U.a U.b X s t rs zf (min u w) (max u w) = (A, x, y)) :
    (x = u ∧ y = w) ∨ (x = w ∧ y = u) := by
  by_cases hst' : (u = s ∧ w = t) ∨ (u = t ∧ w = s)
  · rw [ur_st I.graph U.a U.b X s t rs zf hu hw hst'] at hr
    simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl, rfl⟩ := hr
    rcases hst' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  by_cases hws : w = s
  · subst hws
    rw [ur_s I.graph U.a U.b X w t rs zf hu hw huw (fun e => hst' (Or.inr ⟨e, rfl⟩))
      (Or.inl ⟨rfl, rfl⟩)] at hr
    simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl, rfl⟩ := hr
    exact Or.inl ⟨rfl, rfl⟩
  by_cases hus : u = s
  · subst hus
    rw [ur_s I.graph U.a U.b X u t rs zf hw hu hws (fun e => hst' (Or.inl ⟨rfl, e⟩))
      (Or.inr ⟨rfl, rfl⟩)] at hr
    simp only [Prod.mk.injEq] at hr; obtain ⟨-, rfl, rfl⟩ := hr
    exact Or.inr ⟨rfl, rfl⟩
  obtain ⟨x', y', hxy, hr', -⟩ := ur_RR I.graph U.a U.b X s t rs zf hu hw hus hws
  rw [hr] at hr'; simp only [Prod.mk.injEq] at hr'; obtain ⟨-, rfl, rfl⟩ := hr'
  exact hxy

/-- A root either keeps her goods of `E_{p,q}` or receives exactly `a_{p,q}`. -/
lemma root_keep (hc : DCtx U X s t rs zf) {p q : Fin n} (hp : ¬ IsResented U X p) (hqp : q ≠ p) :
    X p ∩ I.graph.Eij p q ⊆ dumpAlloc I.graph U.a U.b X s t rs zf p ∨
      dumpAlloc I.graph U.a U.b X s t rs zf p ∩ I.graph.Eij p q = U.a p q := by
  have hc' := hc
  obtain ⟨⟨⟨⟨hO, hUn, hF, h4⟩, hh⟩, hDP⟩, ⟨hst, hsnr, htnr, hXs⟩, hsnone, hrs, hzf⟩ := hc
  have hpr : ¬ rho rs p := fun h => hp (rr_root U hc' h)
  have hpq : p ≠ q := Ne.symm hqp
  by_cases hq : rho rs q
  · have hqR := rr_root U hc' hq
    have hr := ur_Rr I.graph U.a U.b X s t rs zf (u := p) (w := q) hpr hq (Or.inl ⟨rfl, rfl⟩)
    by_cases h1 : resOf rs q = p
    · rw [if_pos h1] at hr
      left
      have hi := inter_of U hc' hpq hr p
      rw [if_neg hpq, if_pos rfl] at hi
      have hXq : X q = U.a q p := (hDP p q (h1 ▸ res_spec U hc' hqR)).1
      intro g hg
      have : g ∈ dumpAlloc I.graph U.a U.b X s t rs zf p ∩ I.graph.Eij p q := by
        rw [hi]
        refine Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hg).2, fun hga => ?_⟩
        exact Finset.disjoint_left.1 (hO.1 hpq) (Finset.mem_inter.1 hg).1 (hXq ▸ hga)
      exact (Finset.mem_inter.1 this).1
    · rw [if_neg h1] at hr
      right
      have hi := inter_of U hc' hpq hr p
      rw [if_pos rfl] at hi; exact hi
  · by_cases hst' : (p = s ∧ q = t) ∨ (p = t ∧ q = s)
    · left
      have hr := ur_st I.graph U.a U.b X s t rs zf hpr hq hst'
      have hi := inter_of U hc' hpq hr p
      rcases hst' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_pos rfl] at hi
        intro g hg
        have : g ∈ dumpAlloc I.graph U.a U.b X p q rs zf p ∩ I.graph.Eij p q := by
          rw [hi]; exact (Finset.mem_inter.1 hg).1
        exact (Finset.mem_inter.1 this).1
      · rw [if_neg hpq, if_pos rfl] at hi
        intro g hg
        have : g ∈ dumpAlloc I.graph U.a U.b X q p rs zf p ∩ I.graph.Eij p q := by
          rw [hi]
          exact Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 hg).2, fun h' =>
            Finset.disjoint_left.1 (hO.1 hpq) (Finset.mem_inter.1 hg).1 h'⟩
        exact (Finset.mem_inter.1 this).1
    by_cases hqs : q = s
    · subst hqs
      right
      have hr := ur_s I.graph U.a U.b X q t rs zf (u := p) (w := q) hpr hq hpq
        (fun e => hst' (Or.inr ⟨e, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)
      have hi := inter_of U hc' hpq hr p
      rw [if_pos rfl] at hi; exact hi
    by_cases hps : p = s
    · subst hps
      left
      intro g hg
      exfalso
      obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hg
      have hsE : X p ⊆ I.graph.Eij p t := by
        rcases hXs with h | h <;> rw [h]
        · exact a_sub U p t
        · rw [Eij_comm]; exact b_sub U t p
      have hqt : q ≠ t := fun e => hst' (Or.inl ⟨rfl, e⟩)
      exact Finset.disjoint_left.1 (Eij_disj (Ne.symm hqt)) (hsE h1) h2
    left
    exact (keep_RR U hc' hpq hpr hq hps hqs).1

end Dump5

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section Dump6

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t : Fin n} {rs : Fin n → Fin n → Prop} {zf : Fin n → Fin n → Fin n}

lemma dump_structure (hI : I.Cancelable) (hc : DCtx U X s t rs zf) :
    DumpingStructure U X (dumpAlloc I.graph U.a U.b X s t rs zf) {(s, t)} := by
  have hc' := hc
  obtain ⟨⟨⟨⟨hO, hUn, hF, h4⟩, hh⟩, hDP⟩, ⟨hst, hsnr, htnr, hXs⟩, hsnone, hrs, hzf⟩ := hc
  set XD := dumpAlloc I.graph U.a U.b X s t rs zf with hXD
  have hsr : ¬ rho rs s := fun h => hsnr (rr_root U hc' h)
  have htr : ¬ rho rs t := fun h => htnr (rr_root U hc' h)
  have hXsE : X s ⊆ I.graph.Eij s t := by
    rcases hXs with h | h <;> rw [h]
    · exact a_sub U s t
    · rw [Eij_comm]; exact b_sub U t s
  -- pieces of a pair with given receivers
  have holds_xy : ∀ u w, u ≠ w → ∀ A x y,
      drule I.graph U.a U.b X s t rs zf (min u w) (max u w) = (A, x, y) → x ≠ y →
      XD x ∩ I.graph.Eij u w = A ∧ XD y ∩ I.graph.Eij u w = I.graph.Eij u w \ A := by
    intro u w huw A x y hr hxy
    have h1 := inter_of U hc' huw hr x
    have h2 := inter_of U hc' huw hr y
    rw [if_pos rfl] at h1; rw [if_neg (Ne.symm hxy), if_pos rfl] at h2
    exact ⟨h1, h2⟩
  refine ⟨dumpAlloc_alloc _ _ _ _ _ _ _ _, dumpAlloc_complete _ _ _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro st hst'; rw [Finset.mem_singleton] at hst'; subst hst'
    exact ⟨hst, hsnr, htnr, hXs⟩
  · -- 1. root–root pairs
    intro p r hpr hp hr
    have hpr' : ¬ rho rs p := fun h => hp (rr_root U hc' h)
    have hrr' : ¬ rho rs r := fun h => hr (rr_root U hc' h)
    obtain ⟨A, x, y, hd, hxy, A', B', hpart, hcase⟩ := pair_ok U hc' hpr
    obtain ⟨h1, h2⟩ := holds_xy p r hpr A x y hd hxy
    refine ⟨A', B', hpart, ?_⟩
    unfold Holds
    rcases roots_xy U hc' hpr hpr' hrr' hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Eij_comm I.graph y x, h1, h2]
      rcases hcase with ⟨h3, h4'⟩ | ⟨h3, h4'⟩
      · exact Or.inl ⟨h3, h4'⟩
      · exact Or.inr ⟨h3, h4'⟩
    · rw [Eij_comm I.graph x y, h1, h2]
      rcases hcase with ⟨h3, h4'⟩ | ⟨h3, h4'⟩
      · exact Or.inr ⟨h4', h3⟩
      · exact Or.inl ⟨h4', h3⟩
  · -- 2. the support pair
    intro st hst'; rw [Finset.mem_singleton] at hst'; subst hst'
    have hd := ur_st I.graph U.a U.b X s t rs zf (u := s) (w := t) hsr htr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨h1, h2⟩ := holds_xy s t hst _ _ _ hd hst
    refine ⟨?_, ?_, ?_⟩
    · unfold Holds; rw [Eij_comm I.graph t s]; exact h2
    · ext g
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hg, hgt⟩
        refine ⟨?_, hgt⟩
        obtain ⟨w, hwt, hgw⟩ := ends_split hgt
        by_cases hws : w = s
        · subst hws
          have : g ∈ XD w ∩ I.graph.Eij w t := Finset.mem_inter.2 ⟨hg, by rw [Eij_comm]; exact hgw⟩
          rw [h1] at this; exact this
        · exfalso
          obtain ⟨A, x, y, hd', hxy, -⟩ := pair_ok U hc' (Ne.symm hwt)
          have hown := (mem_D_iff U hgw hd' s).1 hg
          obtain ⟨hyR, hxR⟩ := recipient_root U hc' (Ne.symm hwt) hd'
          -- the receivers of `E_{t,w}` are never `s`
          by_cases hwr : rho rs w
          · rw [ur_Rr I.graph U.a U.b X s t rs zf (u := t) (w := w) htr hwr
              (Or.inl ⟨rfl, rfl⟩)] at hd'
            have hwR := rr_root U hc' hwr
            by_cases h5 : resOf rs w = t
            · rw [if_pos h5] at hd'; simp only [Prod.mk.injEq] at hd'
              obtain ⟨rfl, rfl, rfl⟩ := hd'
              split_ifs at hown
              · exact hsnr (hown ▸ hwR)
              · exact hst hown.symm
            · rw [if_neg h5, if_pos (Or.inr rfl)] at hd'; simp only [Prod.mk.injEq] at hd'
              obtain ⟨rfl, rfl, rfl⟩ := hd'
              split_ifs at hown
              · exact hst hown.symm
              · exact res_ne_s U hc' hwR hown
          · obtain ⟨x', y', hxy', hd'', -⟩ := ur_RR I.graph U.a U.b X s t rs zf (u := t) (w := w)
              htr hwr (Ne.symm hst) hws
            rw [hd''] at hd'; simp only [Prod.mk.injEq] at hd'; obtain ⟨-, rfl, rfl⟩ := hd'
            split_ifs at hown <;> rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hst hown.symm
            · exact hws hown
            · exact hws hown
            · exact hst hown.symm
      · rintro ⟨hg, hgt⟩
        refine ⟨?_, hgt⟩
        have : g ∈ XD s ∩ I.graph.Eij s t := by rw [h1]; exact hg
        exact (Finset.mem_inter.1 this).1
    · intro p hp hps hpt
      have hpr' : ¬ rho rs p := fun h => hp (rr_root U hc' h)
      have hd := ur_s I.graph U.a U.b X s t rs zf (u := p) (w := s) hpr' hsr hps hpt
        (Or.inl ⟨rfl, rfl⟩)
      obtain ⟨h1, h2⟩ := holds_xy p s hps _ _ _ hd hps
      unfold Holds
      refine ⟨h1, ?_⟩
      rw [Eij_comm I.graph s p, h2, Eij_sdiff_a]
  · -- 3. roots
    intro p hp
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hqR => ⟨fun hpq => ?_, fun r hrq hrp => ?_⟩⟩
    · by_cases hqp : q = p
      · subst hqp
        have : U.a q q = ∅ := Finset.subset_empty.1 ((a_sub U q q).trans (by rw [Eij_self]))
        rw [this]; exact Finset.empty_subset _
      rcases root_keep U hc' hp hqp with h | h
      · exact fun g hg => h (Finset.mem_inter.2 ⟨hq hg, a_sub U p q hg⟩)
      · rw [← h]; exact Finset.inter_subset_left
    · by_cases hqp : q = p
      · subst hqp
        have : U.b q q = ∅ := Finset.subset_empty.1 ((b_sub U q q).trans (by rw [Eij_self]))
        rw [this]; exact Or.inr (Finset.empty_subset _)
      rcases root_keep U hc' hp hqp with h | h
      · exact Or.inr (fun g hg => h (Finset.mem_inter.2 ⟨hq hg, by
          rw [Eij_comm]; exact b_sub U q p hg⟩))
      · left; rw [← h]; exact Finset.inter_subset_left
    · have hpr' : ¬ rho rs p := fun h => hp (rr_root U hc' h)
      have hqr : rho rs q := (rho_iff U hc' q).2 hqR
      have hqp : p ≠ q := hpq.1
      have hd := ur_Rr I.graph U.a U.b X s t rs zf (u := p) (w := q) hpr' hqr (Or.inl ⟨rfl, rfl⟩)
      rw [if_pos (res_eq U hI hc' hpq)] at hd
      have h2 := (holds_xy p q hqp _ _ _ hd (Ne.symm hqp)).2
      unfold Holds; rw [h2, Eij_comm, ← b_eq]
    · have hpr' : ¬ rho rs p := fun h => hp (rr_root U hc' h)
      have hqr : rho rs q := (rho_iff U hc' q).2 hqR
      have hqp : p ≠ q := fun e => hp (e ▸ hqR)
      have hd := ur_Rr I.graph U.a U.b X s t rs zf (u := p) (w := q) hpr' hqr (Or.inl ⟨rfl, rfl⟩)
      have hne : resOf rs q ≠ p := by rw [res_eq U hI hc' hrq]; exact hrp
      rw [if_neg hne] at hd
      have hy : p ≠ (if p = s ∨ p = t then resOf rs q else s) := by
        split_ifs with h5
        · exact Ne.symm hne
        · exact fun e => h5 (Or.inl e)
      exact (holds_xy p q hqp _ _ _ hd hy).1
  · -- 4. one partition per pair
    intro i j hij
    obtain ⟨A, x, y, hd, hxy, A', B', hpart, hcase⟩ := pair_ok U hc' hij
    refine ⟨A', B', hpart, fun l => ?_⟩
    rw [inter_of U hc' hij hd l]
    split_ifs
    · rcases hcase with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h3)
    · rcases hcase with ⟨-, h3⟩ | ⟨-, h3⟩
      · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl h3)
    · exact Or.inl rfl
  · -- unallocated goods go to roots
    intro g hg l hl hlR
    obtain ⟨u, w, huw, hgE⟩ := ends_pair g
    obtain ⟨A, x, y, hd, hxy, -⟩ := pair_ok U hc' huw
    have hown := (mem_D_iff U hgE hd l).1 hl
    obtain ⟨hyR, hxR⟩ := recipient_root U hc' huw hd
    split_ifs at hown with hgA
    · subst hown
      rcases hxR with h | ⟨-, h⟩
      · exact h hlR
      · exact hg (mem_allocated.2 ⟨x, h ▸ hgA⟩)
    · subst hown; exact hyR hlR
  · -- 5. resented bundles are unchanged
    intro q hqR
    ext g
    constructor
    · intro hg
      obtain ⟨u, w, huw, hgE⟩ := ends_pair g
      obtain ⟨A, x, y, hd, hxy, -⟩ := pair_ok U hc' huw
      have hown := (mem_D_iff U hgE hd q).1 hg
      obtain ⟨hyR, hxR⟩ := recipient_root U hc' huw hd
      split_ifs at hown with hgA
      · subst hown
        rcases hxR with h | ⟨-, h⟩
        · exact absurd hqR h
        · rw [← h]; exact hgA
      · subst hown; exact absurd hqR hyR
    · intro hg
      have hres := res_spec U hc' hqR
      set p := resOf rs q
      have hXq : X q = U.a q p := (hDP p q hres).1
      have hpR : ¬ IsResented U X p := res_root U hc' hqR
      have hpr' : ¬ rho rs p := fun h => hpR (rr_root U hc' h)
      have hqr : rho rs q := (rho_iff U hc' q).2 hqR
      have hqp : q ≠ p := hres.1.symm
      have hd := ur_Rr I.graph U.a U.b X s t rs zf (u := q) (w := p) hpr' hqr (Or.inr ⟨rfl, rfl⟩)
      rw [if_pos rfl] at hd
      have h1 := (holds_xy q p hqp _ _ _ hd hqp).1
      have : g ∈ XD q ∩ I.graph.Eij q p := by rw [h1, ← hXq]; exact hg
      exact (Finset.mem_inter.1 this).1

end Dump6

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section Dump7

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t : Fin n} {rs : Fin n → Fin n → Prop} {zf : Fin n → Fin n → Fin n}

lemma piece_le (hc : DCtx U X s t rs zf) {u w : Fin n} (huw : u ≠ w) (l : Fin n) :
    I.v u (dumpAlloc I.graph U.a U.b X s t rs zf l ∩ I.graph.Eij u w) ≤ I.v u (U.a u w) := by
  obtain ⟨A, x, y, hd, hxy, A', B', hpart, hcase⟩ := pair_ok U hc huw
  rw [inter_of U hc huw hd l]
  have hA' : I.v u A' ≤ I.v u (U.a u w) := by
    rcases hpart with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact unit_le_a U (Or.inl h1)
    · exact unit_le_a U (Or.inr (Or.inr (Or.inl h1)))
  have hB' : I.v u B' ≤ I.v u (U.a u w) := by
    rcases hpart with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact unit_le_a U (Or.inr (Or.inl h1))
    · exact unit_le_a U (Or.inr (Or.inr (Or.inr h1)))
  split_ifs
  · rcases hcase with ⟨h3, -⟩ | ⟨h3, -⟩
    · rw [h3]; exact hA'
    · rw [h3]; exact hB'
  · rcases hcase with ⟨-, h3⟩ | ⟨-, h3⟩
    · rw [h3]; exact hB'
    · rw [h3]; exact hA'
  · exact v_empty_le _ _

lemma sum_le {i : Fin n} (hi : IsCancelable (I.v i)) (P Q R : Fin n → Finset (Fin m))
    (P0 Q0 : Finset (Fin m)) (h0 : I.v i P0 ≤ I.v i Q0) (W : Finset (Fin n)) :
    (∀ w ∈ W, I.v i (P w) ≤ I.v i (Q w)) →
      (∀ w ∈ W, P w ∪ Q w ⊆ R w) → (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (R w) (R w')) →
      (∀ w ∈ W, Disjoint (P0 ∪ Q0) (R w)) →
      I.v i (P0 ∪ W.biUnion P) ≤ I.v i (Q0 ∪ W.biUnion Q) := by
  induction W using Finset.induction_on with
  | empty => intros; simpa using h0
  | insert a W haW ih =>
    intro hw hR hRd h0d
    have ih' := ih (fun w hw' => hw w (Finset.mem_insert_of_mem hw'))
      (fun w hw' => hR w (Finset.mem_insert_of_mem hw'))
      (fun w hw' w' hw'' => hRd w (Finset.mem_insert_of_mem hw') w' (Finset.mem_insert_of_mem hw''))
      (fun w hw' => h0d w (Finset.mem_insert_of_mem hw'))
    have e1 : ∀ (S0 : Finset (Fin m)) (F : Fin n → Finset (Fin m)),
        S0 ∪ (insert a W).biUnion F = (S0 ∪ W.biUnion F) ∪ F a := by
      intro S0 F
      rw [Finset.biUnion_insert]; ext g; simp only [Finset.mem_union]; tauto
    rw [e1, e1]
    have hRa := hR a (Finset.mem_insert_self a W)
    have hdis : Disjoint ((P0 ∪ W.biUnion P) ∪ (Q0 ∪ W.biUnion Q)) (P a ∪ Q a) := by
      refine Finset.disjoint_of_subset_right hRa ?_
      have hBP : ∀ F : Fin n → Finset (Fin m), (∀ w ∈ W, F w ⊆ R w) →
          Disjoint (W.biUnion F) (R a) := by
        intro F hF
        rw [Finset.disjoint_biUnion_left]
        intro w hw'
        exact Finset.disjoint_of_subset_left (hF w hw')
          (hRd w (Finset.mem_insert_of_mem hw') a (Finset.mem_insert_self a W)
            (fun e => haW (e ▸ hw')))
      have h0a := h0d a (Finset.mem_insert_self a W)
      rw [Finset.disjoint_union_left] at h0a
      simp only [Finset.disjoint_union_left]
      refine ⟨⟨h0a.1, hBP P ?_⟩, h0a.2, hBP Q ?_⟩
      · intro w hw'; exact Finset.subset_union_left.trans (hR w (Finset.mem_insert_of_mem hw'))
      · intro w hw'; exact Finset.subset_union_right.trans (hR w (Finset.mem_insert_of_mem hw'))
    exact observation_2_1 I.toFairDivisionInstance i hi _ _ _ _ ih'
      (hw a (Finset.mem_insert_self a W)) hdis

lemma recv_of (hc : DCtx U X s t rs zf) {u w : Fin n} (huw : u ≠ w) {A : Finset (Fin m)}
    {x y : Fin n} (hr : drule I.graph U.a U.b X s t rs zf (min u w) (max u w) = (A, x, y))
    {g : Fin m} (hg : g ∈ I.graph.Eij u w) {l : Fin n}
    (hl : g ∈ dumpAlloc I.graph U.a U.b X s t rs zf l) : l = x ∨ l = y := by
  have := (mem_D_iff U hg hr l).1 hl
  split_ifs at this
  · exact Or.inl this.symm
  · exact Or.inr this.symm

lemma v_split (i : Fin n) (S T : Finset (Fin m)) (h : S ∩ I.graph.E i ⊆ T) :
    I.v i S ≤ I.v i T := by
  rw [I.supported i S]; exact mono h

lemma not_strong_of {Y : Alloc n m} {i j : Fin n} (h : I.v i (Y j) ≤ I.v i (Y i)) :
    ¬ StronglyEnvies I.v Y i j := by
  rintro ⟨g, -, hg⟩
  exact absurd (lt_of_lt_of_le hg ((mono (Finset.erase_subset g (Y j))).trans h)) (lt_irrefl _)

/-- Case `t`: agent `t` does not envy a root `j ∉ {s, t}`. -/
lemma t_no_envy (hc : DCtx U X s t rs zf) (hI : I.Cancelable)
    (htc : ∀ p q, Resents U X p q → p ≠ t → I.v t (Dset U X t ∪ U.a t p) ≤ I.v t (X t))
    {j : Fin n} (hj : ¬ IsResented U X j) (hjs : j ≠ s) (hjt : j ≠ t) :
    I.v t (dumpAlloc I.graph U.a U.b X s t rs zf j) ≤ I.v t (X t) := by
  have hc' := hc
  obtain ⟨⟨⟨⟨hO, hUn, hF, h4⟩, hh⟩, hDP⟩, ⟨hst, hsnr, htnr, hXs⟩, hsnone, hrs, hzf⟩ := hc
  set XD := dumpAlloc I.graph U.a U.b X s t rs zf with hXD
  have hsr : ¬ rho rs s := fun h => hsnr (rr_root U hc' h)
  have htr : ¬ rho rs t := fun h => htnr (rr_root U hc' h)
  set Rj := Finset.univ.filter (fun w => Resents U X j w) with hRj
  have hsub : XD j ∩ I.graph.E t ⊆ (XD j ∩ I.graph.Eij t j) ∪ Rj.biUnion (fun q => U.b t q) := by
    intro g hg
    obtain ⟨hgj, hgt⟩ := Finset.mem_inter.1 hg
    obtain ⟨w, hwt, hgw⟩ := ends_split hgt
    by_cases hwj : w = j
    · subst hwj; exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hgj, hgw⟩)
    · by_cases hwr : rho rs w
      · have hd := ur_Rr I.graph U.a U.b X s t rs zf (u := t) (w := w) htr hwr (Or.inl ⟨rfl, rfl⟩)
        by_cases h5 : resOf rs w = t
        · rw [if_pos h5] at hd
          rcases recv_of U hc' (Ne.symm hwt) hd hgw hgj with h | h
          · exact absurd h.symm hwj
          · exact absurd h hjt
        · rw [if_neg h5, if_pos (Or.inr rfl)] at hd
          have hmem := (mem_D_iff U hgw hd j).1 hgj
          split_ifs at hmem with hga
          · exact absurd hmem.symm hjt
          · apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            refine ⟨w, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have := res_spec U hc' (rr_root U hc' hwr)
              rw [hmem] at this; exact this
            · rw [← Eij_sdiff_a]; exact Finset.mem_sdiff.2 ⟨hgw, hga⟩
      · exfalso
        by_cases hws : w = s
        · subst hws
          have hd := ur_st I.graph U.a U.b X w t rs zf (u := t) (w := w) htr hwr
            (Or.inr ⟨rfl, rfl⟩)
          rcases recv_of U hc' (Ne.symm hwt) hd hgw hgj with h | h
          · exact hjs h
          · exact hjt h
        · obtain ⟨x', y', hxy', hd', -⟩ := ur_RR I.graph U.a U.b X s t rs zf (u := t) (w := w)
            htr hwr (Ne.symm hst) hws
          rcases recv_of U hc' (Ne.symm hwt) hd' hgw hgj with h | h <;>
            rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hjt h
          · exact absurd h.symm hwj
          · exact absurd h.symm hwj
          · exact hjt h
  have hRj : ∀ q ∈ Rj, IsResented U X q ∧ q ≠ j ∧ q ≠ t := by
    intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨⟨j, hq.2⟩, fun e => hj (e ▸ ⟨j, hq.2⟩), fun e => htnr (e ▸ ⟨j, hq.2⟩)⟩
  have h1 : I.v t (XD j) ≤ I.v t (U.a t j ∪ Rj.biUnion (fun q => U.b q t)) := by
    refine (v_split t _ _ hsub).trans ?_
    refine sum_le (hI t) (fun q => U.b t q) (fun q => U.b q t) (fun q => I.graph.Eij t q)
      _ _ (piece_le U hc' (Ne.symm hjt) j) Rj ?_ ?_ ?_ ?_
    · intro q _
      exact (U.balanced t q).2.trans (min_le_right _ _)
    · intro q _
      exact Finset.union_subset (b_sub U t q) (by rw [Eij_comm]; exact b_sub U q t)
    · intro q _ q' _ hqq; exact Eij_disj hqq
    · intro q hq
      obtain ⟨-, hqj, -⟩ := hRj q hq
      refine Finset.disjoint_of_subset_left
        (Finset.union_subset Finset.inter_subset_right (a_sub U t j)) (Eij_disj (Ne.symm hqj))
  have hD : Rj.biUnion (fun q => U.b q t) ⊆ Dset U X t := by
    unfold Dset
    refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_
    intro q hq
    unfold resentedSet
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (hRj q hq).1⟩
  by_cases hne : Rj.Nonempty
  · obtain ⟨q, hq⟩ := hne
    rw [Finset.mem_filter] at hq
    refine h1.trans ((mono (Finset.union_subset_union (le_refl _) hD)).trans ?_)
    rw [Finset.union_comm]; exact htc j q hq.2 hjt
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.biUnion_empty, Finset.union_empty] at h1
    refine h1.trans ?_
    by_contra hlt
    exact hj ⟨t, (resents_iff U).2 ⟨Ne.symm hjt, lt_of_not_ge hlt⟩⟩

/-- Case of a root `i ∉ {s, t}`: it does not envy a root `j ≠ s`. -/
lemma root_no_envy (hc : DCtx U X s t rs zf) {i j : Fin n} (hi : ¬ IsResented U X i)
    (his : i ≠ s) (hit : i ≠ t) (hj : ¬ IsResented U X j) (hjs : j ≠ s) (hij : i ≠ j) :
    I.v i (dumpAlloc I.graph U.a U.b X s t rs zf j) ≤ I.v i (X i) := by
  have hc' := hc
  obtain ⟨⟨⟨⟨hO, hUn, hF, h4⟩, hh⟩, hDP⟩, ⟨hst, hsnr, htnr, hXs⟩, hsnone, hrs, hzf⟩ := hc
  set XD := dumpAlloc I.graph U.a U.b X s t rs zf with hXD
  have hsr : ¬ rho rs s := fun h => hsnr (rr_root U hc' h)
  have hir : ¬ rho rs i := fun h => hi (rr_root U hc' h)
  have hsub : XD j ∩ I.graph.E i ⊆ XD j ∩ I.graph.Eij i j := by
    intro g hg
    obtain ⟨hgj, hgi⟩ := Finset.mem_inter.1 hg
    obtain ⟨w, hwi, hgw⟩ := ends_split hgi
    by_cases hwj : w = j
    · subst hwj; exact Finset.mem_inter.2 ⟨hgj, hgw⟩
    · exfalso
      by_cases hwr : rho rs w
      · have hd := ur_Rr I.graph U.a U.b X s t rs zf (u := i) (w := w) hir hwr (Or.inl ⟨rfl, rfl⟩)
        by_cases h5 : resOf rs w = i
        · rw [if_pos h5] at hd
          rcases recv_of U hc' (Ne.symm hwi) hd hgw hgj with h | h
          · exact absurd h.symm hwj
          · exact hij h.symm
        · have h6 : ¬ (i = s ∨ i = t) := fun h => h.elim his hit
          rw [if_neg h5, if_neg h6] at hd
          rcases recv_of U hc' (Ne.symm hwi) hd hgw hgj with h | h
          · exact hij h.symm
          · exact hjs h
      · by_cases hws : w = s
        · subst hws
          have hd := ur_s I.graph U.a U.b X w t rs zf (u := i) (w := w) hir hwr his hit
            (Or.inl ⟨rfl, rfl⟩)
          rcases recv_of U hc' (Ne.symm hwi) hd hgw hgj with h | h
          · exact hij h.symm
          · exact hjs h
        · obtain ⟨x', y', hxy', hd', -⟩ := ur_RR I.graph U.a U.b X s t rs zf (u := i) (w := w)
            hir hwr his hws
          rcases recv_of U hc' (Ne.symm hwi) hd' hgw hgj with h | h <;>
            rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hij h.symm
          · exact absurd h.symm hwj
          · exact absurd h.symm hwj
          · exact hij h.symm
  refine (v_split i _ _ hsub).trans ((piece_le U hc' hij j).trans ?_)
  by_contra hlt
  exact hj ⟨i, (resents_iff U).2 ⟨hij, lt_of_not_ge hlt⟩⟩

end Dump7

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section Dump8

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t : Fin n} {rs : Fin n → Fin n → Prop} {zf : Fin n → Fin n → Fin n}

/-- Pieces of a pair of two resented agents received by a root `j`. -/
lemma rr_piece (hc : DCtx U X s t rs zf) {i w j : Fin n} (hiR : IsResented U X i)
    (hwR : IsResented U X w) (hwi : w ≠ i) (hjs : j ≠ s) (hpj : resOf rs i ≠ j) :
    (dumpAlloc I.graph U.a U.b X s t rs zf j ∩ I.graph.Eij i w ⊆ U.b i w ∨
      dumpAlloc I.graph U.a U.b X s t rs zf j ∩ I.graph.Eij i w ⊆ U.b w i) ∧
    ((dumpAlloc I.graph U.a U.b X s t rs zf j ∩ I.graph.Eij i w).Nonempty →
      resOf rs w = j ∧ I.v i (Dset U X i ∪ U.a i j) ≤ I.v i (X i)) := by
  have hc' := hc
  have hzf := hc.2.2.2.2
  have hir : rho rs i := (rho_iff U hc' i).2 hiR
  have hwr : rho rs w := (rho_iff U hc' w).2 hwR
  obtain ⟨x, y, hxy, hd⟩ := ur_rr I.graph U.a U.b X s t rs zf (u := i) (w := w) hir hwr
  by_cases e : resOf rs i = resOf rs w
  · have hxr : resOf rs x = resOf rs i := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact e.symm
    have hxy' : resOf rs x = resOf rs y := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e
      · exact e.symm
    rw [if_pos hxy'] at hd
    rw [inter_of U hc' (Ne.symm hwi) hd j, if_neg (fun h => hpj (hxr ▸ h.symm)), if_neg hjs]
    exact ⟨Or.inl (Finset.empty_subset _), fun h => absurd h Finset.not_nonempty_empty⟩
  · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_neg e] at hd
      rw [inter_of U hc' (Ne.symm hwi) hd j, if_neg hjs]
      by_cases hz : j = zf x y
      · rw [if_pos hz, Eij_sdiff_a]
        refine ⟨Or.inl (le_refl _), fun _ => ?_⟩
        rcases hzf x y hiR hwR e with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact absurd (hz.trans h1) (Ne.symm hpj)
        · rw [← h1, ← hz] at h2; exact ⟨h1 ▸ hz.symm, h2⟩
      · rw [if_neg hz]
        exact ⟨Or.inl (Finset.empty_subset _), fun h => absurd h Finset.not_nonempty_empty⟩
    · rw [if_neg (Ne.symm e)] at hd
      rw [inter_of U hc' (Ne.symm hwi) hd j, if_neg hjs]
      by_cases hz : j = zf x y
      · rw [if_pos hz, Eij_comm, Eij_sdiff_a]
        refine ⟨Or.inr (le_refl _), fun _ => ?_⟩
        rcases hzf x y hwR hiR (Ne.symm e) with ⟨h1, h2⟩ | ⟨h1, -⟩
        · rw [← h1, ← hz] at h2; exact ⟨h1 ▸ hz.symm, h2⟩
        · exact absurd (hz.trans h1) (Ne.symm hpj)
      · rw [if_neg hz]
        exact ⟨Or.inl (Finset.empty_subset _), fun h => absurd h Finset.not_nonempty_empty⟩

/-- A resented agent `i` does not envy a root `j ≠ s` that does not resent it. -/
lemma res_no_envy (hI : I.Cancelable) (hc : DCtx U X s t rs zf) {i j : Fin n}
    (hiR : IsResented U X i) (hj : ¬ IsResented U X j) (hjs : j ≠ s) (hij : i ≠ j)
    (hnr : ¬ Resents U X j i) :
    I.v i (dumpAlloc I.graph U.a U.b X s t rs zf j) ≤ I.v i (X i) := by
  have hc' := hc
  obtain ⟨⟨⟨⟨hO, hUn, hF, h4⟩, hh⟩, hDP⟩, ⟨hst, hsnr, htnr, hXs⟩, hsnone, hrs, hzf⟩ := hc
  set XD := dumpAlloc I.graph U.a U.b X s t rs zf with hXD
  have hir : rho rs i := (rho_iff U hc' i).2 hiR
  have hpj : resOf rs i ≠ j := fun e => hnr (e ▸ res_spec U hc' hiR)
  have hires : ∀ y, ¬ Resents U X i y := fun y h => hh _ _ _ (res_spec U hc' hiR) h
  set Rj := Finset.univ.filter (fun w => Resents U X j w) with hRj
  have hRj : ∀ q ∈ Rj, IsResented U X q ∧ q ≠ i ∧ q ≠ j := by
    intro q hq
    rw [Finset.mem_filter] at hq
    refine ⟨⟨j, hq.2⟩, fun e => hnr (e ▸ hq.2), fun e => hj (e ▸ ⟨j, hq.2⟩)⟩
  have hsub : XD j ∩ I.graph.E i ⊆
      (XD j ∩ I.graph.Eij i j) ∪ Rj.biUnion (fun w => XD j ∩ I.graph.Eij i w) := by
    intro g hg
    obtain ⟨hgj, hgi⟩ := Finset.mem_inter.1 hg
    obtain ⟨w, hwi, hgw⟩ := ends_split hgi
    by_cases hwj : w = j
    · subst hwj; exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hgj, hgw⟩)
    · by_cases hwR : IsResented U X w
      · have hne : (XD j ∩ I.graph.Eij i w).Nonempty := ⟨g, Finset.mem_inter.2 ⟨hgj, hgw⟩⟩
        obtain ⟨hrw, -⟩ := (rr_piece U hc' hiR hwR hwi hjs hpj).2 hne
        apply Finset.mem_union_right
        rw [Finset.mem_biUnion]
        refine ⟨w, ?_, Finset.mem_inter.2 ⟨hgj, hgw⟩⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have := res_spec U hc' hwR
        rw [hrw] at this; exact this
      · exfalso
        have hwr : ¬ rho rs w := fun h => hwR (rr_root U hc' h)
        have hd := ur_Rr I.graph U.a U.b X s t rs zf (u := i) (w := w) (p := w) (q := i) hwr hir
          (Or.inr ⟨rfl, rfl⟩)
        by_cases h5 : resOf rs i = w
        · rw [if_pos h5] at hd
          rcases recv_of U hc' (Ne.symm hwi) hd hgw hgj with h | h
          · exact hij h.symm
          · exact hwj h.symm
        · rw [if_neg h5] at hd
          by_cases h6 : w = s ∨ w = t
          · rw [if_pos h6] at hd
            rcases recv_of U hc' (Ne.symm hwi) hd hgw hgj with h | h
            · exact hwj h.symm
            · exact hpj h.symm
          · rw [if_neg h6] at hd
            rcases recv_of U hc' (Ne.symm hwi) hd hgw hgj with h | h
            · exact hwj h.symm
            · exact hjs h
  by_cases hex : ∃ w ∈ Rj, (XD j ∩ I.graph.Eij i w).Nonempty
  · obtain ⟨w, hw, hne⟩ := hex
    obtain ⟨hwR, hwi, -⟩ := hRj w hw
    obtain ⟨-, hD⟩ := (rr_piece U hc' hiR hwR hwi hjs hpj).2 hne
    have h1 : I.v i (XD j) ≤ I.v i (U.a i j ∪ Rj.biUnion (fun q => U.b q i)) := by
      refine (v_split i _ _ hsub).trans ?_
      refine sum_le (hI i) (fun q => XD j ∩ I.graph.Eij i q) (fun q => U.b q i)
        (fun q => I.graph.Eij i q) _ _ (piece_le U hc' hij j) Rj ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨hqR, hqi, -⟩ := hRj q hq
        rcases (rr_piece U hc' hiR hqR hqi hjs hpj).1 with h | h
        · exact (mono h).trans ((U.balanced i q).2.trans (min_le_right _ _))
        · exact mono h
      · intro q _
        exact Finset.union_subset Finset.inter_subset_right
          (by rw [Eij_comm]; exact b_sub U q i)
      · intro q _ q' _ hqq; exact Eij_disj hqq
      · intro q hq
        obtain ⟨-, -, hqj⟩ := hRj q hq
        exact Finset.disjoint_of_subset_left
          (Finset.union_subset Finset.inter_subset_right (a_sub U i j)) (Eij_disj (Ne.symm hqj))
    have hDs : Rj.biUnion (fun q => U.b q i) ⊆ Dset U X i := by
      unfold Dset
      refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_
      intro q hq
      unfold resentedSet
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (hRj q hq).1⟩
    refine h1.trans ((mono (Finset.union_subset_union (le_refl _) hDs)).trans ?_)
    rw [Finset.union_comm]; exact hD
  · have hsub' : XD j ∩ I.graph.E i ⊆ XD j ∩ I.graph.Eij i j := by
      intro g hg
      rcases Finset.mem_union.1 (hsub hg) with h | h
      · exact h
      · exfalso
        rw [Finset.mem_biUnion] at h
        obtain ⟨w, hw, hgw⟩ := h
        exact hex ⟨w, hw, g, hgw⟩
    refine (v_split i _ _ hsub').trans ((piece_le U hc' hij j).trans ?_)
    by_contra hlt
    exact hires j ((resents_iff U).2 ⟨hij, lt_of_not_ge hlt⟩)

lemma dump_efx (hI : I.Cancelable) (hc : DCtx U X s t rs zf)
    (htc : ∀ p q, Resents U X p q → p ≠ t → I.v t (Dset U X t ∪ U.a t p) ≤ I.v t (X t)) :
    IsCompleteEFX I.v (dumpAlloc I.graph U.a U.b X s t rs zf) := by
  obtain ⟨hmono, hstrong, hres, hused⟩ :=
    lemma_5_4 I hI U X _ {(s, t)} hc.1 (dump_structure U hI hc)
  have hst := hused (s, t) (Finset.mem_singleton_self _)
  have hsnr : ¬ IsResented U X s := hc.2.1.2.1
  refine ⟨dumpAlloc_alloc _ _ _ _ _ _ _ _, dumpAlloc_complete _ _ _ _ _ _ _ _, ?_⟩
  intro i j hij
  by_cases hjR : IsResented U X j
  · exact hstrong j hjR i hij
  by_cases hjs : j = s
  · rw [hjs]; exact not_strong_of (le_of_not_gt (hst.1 i (hjs ▸ hij)))
  by_cases his : i = s
  · rw [his]; exact hst.2 j hjs
  by_cases hr : IsResented U X i ∧ Resents U X j i
  · exact not_strong_of (le_of_not_gt (hres j i hr.2))
  refine not_strong_of ((?_ : I.v i _ ≤ I.v i (X i)).trans (hmono i))
  by_cases hit : i = t
  · rw [hit]; exact t_no_envy U hc hI htc hjR hjs (fun e => hij (hit.trans e.symm))
  by_cases hiR : IsResented U X i
  · exact res_no_envy U hI hc hiR hjR hjs hij (fun h => hr ⟨hiR, h⟩)
  · exact root_no_envy U hc hiR his hit hjR hjs hij

end Dump8

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section L74

variable {n m : ℕ}

/-- `A_i(X)` computed from the graph and the bundles `a` only. -/
noncomputable def AsetG (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m)
    (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ X j ∩ Γ.Eij i j = ∅).biUnion
      (fun j => a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ (X j ∩ Γ.Eij i j).Nonempty).biUnion
      (fun j => Γ.Eij i j \ X j)

noncomputable def updU1G (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (i j : Fin n) : Alloc n m :=
  Function.update (Function.update X j (b i j ∪ AsetG Γ a X j)) i (a i j)

noncomputable def L74 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (Z : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun x => (x, Z x)) ++
    (List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => (x, a x y))) ++
    (List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => (x, b x y ∪ AsetG Γ a Z x)))

lemma L74_length (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m)) (Z : Alloc n m) :
    (L74 Γ a b Z).length = n + n * n + n * n := by
  simp [L74, List.length_flatMap, List.sum_replicate]
  omega

def App74 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (w : Fin n → Finset (Fin m) → ℝ) (Z : Alloc n m) (p : Fin n × Fin n) : Prop :=
  p.1 ≠ p.2 ∧ w p.1 (Z p.1) < w p.1 (a p.1 p.2) ∧ Z p.2 = a p.2 p.1 ∧
    w p.2 (Z p.2) < w p.2 (b p.2 p.1 ∪ AsetG Γ a Z p.2)

/-- One round of update rule (U1): query, find an applicable pair, apply U1. -/
noncomputable def step74 (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (Z : Alloc n m) : OracleProg n m (Option (Alloc n m)) :=
  OracleProg.bind (OracleProg.ask (L74 Γ a b Z)) fun w =>
    if h : ∃ p, App74 Γ a b w Z p then
      OracleProg.ret (some (updU1G Γ a b Z (Classical.choose h).1 (Classical.choose h).2))
    else OracleProg.ret none

/-- Resentment read off the answers `w1`. -/
def rsOf (a : Fin n → Fin n → Finset (Fin m)) (Z : Alloc n m) (w1 : Fin n → Finset (Fin m) → ℝ)
    (u w : Fin n) : Prop :=
  u ≠ w ∧ w1 u (Z u) < w1 u (a u w)

noncomputable def DsetG (b : Fin n → Fin n → Finset (Fin m)) (rs : Fin n → Fin n → Prop)
    (x : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => rho rs j).biUnion fun j => b j x

noncomputable def LD1 (a : Fin n → Fin n → Finset (Fin m)) (Z : Alloc n m) :
    List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun x => (x, Z x)) ++
    (List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => (x, a x y)))

noncomputable def LD2 (a b : Fin n → Fin n → Finset (Fin m)) (rs : Fin n → Fin n → Prop) :
    List (Fin n × Finset (Fin m)) :=
  (List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => (x, DsetG b rs x ∪ a x y)))

lemma LD1_length (a : Fin n → Fin n → Finset (Fin m)) (Z : Alloc n m) :
    (LD1 a Z).length = n + n * n := by
  simp [LD1, List.length_flatMap, List.sum_replicate]

lemma LD2_length (a b : Fin n → Fin n → Finset (Fin m)) (rs : Fin n → Fin n → Prop) :
    (LD2 a b rs).length = n * n := by
  simp [LD2, List.length_flatMap, List.sum_replicate]

/-- The comparison `R(u, w)` of Definition 6.3, read off the answers. -/
noncomputable def zfOf (a b : Fin n → Fin n → Finset (Fin m)) (Z : Alloc n m)
    (rs : Fin n → Fin n → Prop) (w1 w2 : Fin n → Finset (Fin m) → ℝ) (u w : Fin n) : Fin n :=
  if w2 w (DsetG b rs w ∪ a w (resOf rs u)) ≤ w1 w (Z w) then resOf rs u else resOf rs w

/-- The dumping phase: two rounds of queries, then the explicit allocation. -/
noncomputable def dumpProg (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (Z : Alloc n m) (s t : Fin n) : OracleProg n m (Alloc n m) :=
  OracleProg.bind (OracleProg.ask (LD1 a Z)) fun w1 =>
    OracleProg.bind (OracleProg.ask (LD2 a b (rsOf a Z w1))) fun w2 =>
      OracleProg.ret (dumpAlloc Γ a b Z s t (rsOf a Z w1) (zfOf a b Z (rsOf a Z w1) w1 w2))

variable {I : MultigraphInstance n m} (U : UnitBundles I)

lemma AsetG_eq (X : Alloc n m) (i : Fin n) : AsetG I.graph U.a X i = Aset U X i := rfl

lemma updU1G_eq (X : Alloc n m) (i j : Fin n) : updU1G I.graph U.a U.b X i j = updateU1 U X i j :=
  rfl

lemma app74_iff (Z : Alloc n m) (p : Fin n × Fin n) :
    App74 I.graph U.a U.b (OracleProg.restrictTo (L74 I.graph U.a U.b Z) I.v) Z p ↔
      Resents U Z p.1 p.2 ∧ Z p.2 = U.a p.2 p.1 ∧
        I.v p.2 (Z p.2) < I.v p.2 (U.b p.2 p.1 ∪ Aset U Z p.2) := by
  have h1 : ∀ x, OracleProg.restrictTo (L74 I.graph U.a U.b Z) I.v x (Z x) = I.v x (Z x) :=
    fun x => OracleProg.restrictTo_of_mem (by simp [L74])
  have h2 : ∀ x y, OracleProg.restrictTo (L74 I.graph U.a U.b Z) I.v x (U.a x y) =
      I.v x (U.a x y) := fun x y => OracleProg.restrictTo_of_mem (by simp [L74])
  have h3 : ∀ x y, OracleProg.restrictTo (L74 I.graph U.a U.b Z) I.v x
      (U.b x y ∪ AsetG I.graph U.a Z x) = I.v x (U.b x y ∪ AsetG I.graph U.a Z x) :=
    fun x y => OracleProg.restrictTo_of_mem (by simp [L74])
  unfold App74 Resents
  rw [h1, h1, h2, h3, AsetG_eq]
  exact ⟨fun ⟨a1, a2, a3, a4⟩ => ⟨⟨a1, a2⟩, a3, a4⟩, fun ⟨⟨a1, a2⟩, a3, a4⟩ => ⟨a1, a2, a3, a4⟩⟩

lemma rsOf_iff (Z : Alloc n m) (x y : Fin n) :
    rsOf U.a Z (OracleProg.restrictTo (LD1 U.a Z) I.v) x y ↔ Resents U Z x y := by
  have h1 : OracleProg.restrictTo (LD1 U.a Z) I.v x (Z x) = I.v x (Z x) :=
    OracleProg.restrictTo_of_mem (by simp [LD1])
  have h2 : OracleProg.restrictTo (LD1 U.a Z) I.v x (U.a x y) = I.v x (U.a x y) :=
    OracleProg.restrictTo_of_mem (by simp [LD1])
  unfold rsOf Resents; rw [h1, h2]

lemma DsetG_eq {Z : Alloc n m} {rs : Fin n → Fin n → Prop} (hrs : ∀ x y, rs x y ↔ Resents U Z x y)
    (x : Fin n) : DsetG U.b rs x = Dset U Z x := by
  unfold DsetG Dset resentedSet rho IsResented
  ext g; simp only [hrs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

def Inv74 (Z : Alloc n m) (s t : Fin n) : Prop :=
  IsHeightOne U Z ∧ IsSupportPair U Z s t ∧ (∀ y, ¬ Resents U Z s y) ∧
    ∀ p q, Resents U Z p q → p ≠ t → I.v t (Dset U Z t ∪ U.a t p) ≤ I.v t (Z t)

noncomputable def cnt74 (Z : Alloc n m) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => Resents U Z p.1 p.2).card

lemma cnt74_le (Z : Alloc n m) : cnt74 U Z ≤ n * n := by
  unfold cnt74
  exact (Finset.card_le_univ _).trans (by simp)

def PD74 (Z : Alloc n m) (s t : Fin n) : Prop :=
  DumpingProperties U Z ∧ IsSupportPair U Z s t ∧ (∀ y, ¬ Resents U Z s y) ∧
    (∀ p q, Resents U Z p q → p ≠ t → I.v t (Dset U Z t ∪ U.a t p) ≤ I.v t (Z t)) ∧
    ¬ ∃ k i l j : Fin n, [k, i, l, j].Nodup ∧ Resents U Z k i ∧ Resents U Z l j ∧
        I.v j (Z j) < I.v j (Dset U Z j ∪ U.a j k) ∧ I.v i (Z i) < I.v i (Dset U Z i ∪ U.a i l)

/-- One application of U1 preserves the hypotheses of Lemma 7.4 and removes a resentment. -/
lemma inv_step (hI : I.Cancelable) {Z : Alloc n m} {s t : Fin n} (hZ : Inv74 U Z s t) {i j : Fin n}
    (happ : U1Applicable U Z i j) :
    Inv74 U (updateU1 U Z i j) s t ∧ cnt74 U (updateU1 U Z i j) < cnt74 U Z := by
  obtain ⟨hH, ⟨hst, hsnr, htnr, hXs⟩, hsnone, htc⟩ := hZ
  obtain ⟨-, -, h3, h4, -⟩ := lemma_5_6 I hI U Z i j happ
  have hij : Resents U Z i j := happ.2.1
  have his : i ≠ s := fun e => hsnone j (e ▸ hij)
  have hjs : j ≠ s := fun e => hsnr ⟨i, e ▸ hij⟩
  have hjt : j ≠ t := fun e => htnr ⟨i, e ▸ hij⟩
  have hZs : updateU1 U Z i j s = Z s := by
    unfold updateU1
    rw [Function.update_of_ne (Ne.symm his), Function.update_of_ne (Ne.symm hjs)]
  have hZi : updateU1 U Z i j i = U.a i j := by unfold updateU1; simp
  have hZt : I.v t (Z t) ≤ I.v t (updateU1 U Z i j t) := by
    by_cases hti : t = i
    · subst hti; rw [hZi]; exact le_of_lt hij.2
    · unfold updateU1
      rw [Function.update_of_ne hti, Function.update_of_ne (Ne.symm hjt)]
  have hres' : ∀ w, IsResented U (updateU1 U Z i j) w → IsResented U Z w :=
    fun w ⟨u, hu⟩ => ⟨u, h3 u w hu⟩
  have hD : Dset U (updateU1 U Z i j) t ⊆ Dset U Z t := by
    unfold Dset
    refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_
    intro q hq
    unfold resentedSet at hq ⊢
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hres' q hq.2⟩
  refine ⟨⟨h4, ⟨hst, fun h => hsnr (hres' s h), fun h => htnr (hres' t h), by rw [hZs]; exact hXs⟩,
    fun y hy => hsnone y (h3 s y hy), fun p q hpq hpt => ?_⟩, ?_⟩
  · exact (mono (Finset.union_subset_union hD (le_refl _))).trans
      ((htc p q (h3 p q hpq) hpt).trans hZt)
  · unfold cnt74
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(i, j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hij
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        have := h.2
        rw [hZi] at this
        exact lt_irrefl _ this
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact h3 _ _ hp

/-- The comparison function built by the dumping program satisfies Definition 6.3. -/
lemma dctx74 {Z : Alloc n m} {s t : Fin n} (hP : PD74 U Z s t) :
    DCtx U Z s t (rsOf U.a Z (OracleProg.restrictTo (LD1 U.a Z) I.v))
      (zfOf U.a U.b Z (rsOf U.a Z (OracleProg.restrictTo (LD1 U.a Z) I.v))
        (OracleProg.restrictTo (LD1 U.a Z) I.v)
        (OracleProg.restrictTo (LD2 U.a U.b (rsOf U.a Z (OracleProg.restrictTo (LD1 U.a Z) I.v)))
          I.v)) := by
  obtain ⟨hDP, hsupp, hsn, htc, hn61⟩ := hP
  set w1 := OracleProg.restrictTo (LD1 U.a Z) I.v with hw1
  set rs := rsOf U.a Z w1 with hrsdef
  have hrs : ∀ x y, rs x y ↔ Resents U Z x y := fun x y => rsOf_iff U Z x y
  have hrho : ∀ x, rho rs x ↔ IsResented U Z x := fun x => by
    unfold rho IsResented; simp only [hrs]
  have hh := hDP.1.2
  have hL1 : ∀ x, w1 x (Z x) = I.v x (Z x) := fun x =>
    OracleProg.restrictTo_of_mem (by simp [LD1])
  have hL2 : ∀ x y, OracleProg.restrictTo (LD2 U.a U.b rs) I.v x (DsetG U.b rs x ∪ U.a x y) =
      I.v x (DsetG U.b rs x ∪ U.a x y) := fun x y =>
    OracleProg.restrictTo_of_mem (by simp [LD2])
  refine ⟨hDP, hsupp, hsn, hrs, ?_⟩
  intro u w hu hw hne
  have hru : Resents U Z (resOf rs u) u := (hrs _ _).1 (resOf_spec ((hrho u).2 hu))
  have hrw : Resents U Z (resOf rs w) w := (hrs _ _).1 (resOf_spec ((hrho w).2 hw))
  unfold zfOf
  rw [hL2, hL1, DsetG_eq U hrs w]
  split_ifs with hc
  · exact Or.inl ⟨rfl, hc⟩
  · refine Or.inr ⟨rfl, ?_⟩
    by_contra hlt
    apply hn61
    have hruw : resOf rs u ≠ w := by
      intro e
      rw [← e] at hrw
      exact hh _ _ _ hrw hru
    have hurw : u ≠ resOf rs w := by
      intro e
      rw [e] at hru
      exact hh _ _ _ hru hrw
    have huw : u ≠ w := fun e => hne (by rw [e])
    refine ⟨resOf rs u, u, resOf rs w, w, ?_, hru, hrw, lt_of_not_ge hc, lt_of_not_ge hlt⟩
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_,
      List.nodup_singleton _⟩⟩⟩
    · simp only [List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, or_false]
      exact ⟨hru.1, hne, hruw⟩
    · simp only [List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, or_false]
      exact ⟨hurw, huw⟩
    · simp only [List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, or_false]
      exact hrw.1

end L74

end EFXMultigraph.S7

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧ (∀ y, ¬ Resents U X s y) ∧
        ∀ p q, Resents U X p q → p ≠ t → I.v t (Dset U X t ∪ U.a t p) ≤ I.v t (X t) := by
  -- the dumping phase, for a fixed support pair `(s, t)`
  have hdump : PolyTimeEFXFrom4 (fun n m I U Z s t _ _ => S7.PD74 U Z s t) := by
    refine ⟨fun n m Γ a b Z s t _ _ => S7.dumpProg Γ a b Z s t,
      Polynomial.X + Polynomial.X * Polynomial.X + Polynomial.X * Polynomial.X, ?_⟩
    intro n m I U Z s t _ _ hI hP
    constructor
    · simp only [S7.dumpProg, OracleProg.eval_bind, OracleProg.eval_ask, OracleProg.eval_ret]
      exact S7.dump_efx U hI (S7.dctx74 U hP) hP.2.2.2.1
    · simp only [S7.dumpProg, OracleProg.queries_bind, OracleProg.queries_ask,
        OracleProg.queries_ret, S7.LD1_length, S7.LD2_length, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X]
      have h1 : n ≤ n + m := by omega
      have h2 : n * n ≤ (n + m) * (n + m) := Nat.mul_le_mul h1 h1
      omega
  -- after the dumping-or-Lemma-6.1 stage
  obtain ⟨AF, pF, hF⟩ := PolyTimeEFXFrom.or lemma_6_1 (PolyTimeEFXFrom4.exists hdump)
  have h4 : PolyTimeEFXFrom4 (fun n m I U X s t _ _ => S7.Inv74 U X s t) := by
    refine ⟨fun n m Γ a b X s t _ _ => OracleProg.bind
      (OracleProg.loop (S7.step74 Γ a b) (n * n + 1) X) (fun Z => AF n m Γ a b Z),
      (Polynomial.X * Polynomial.X + 1) *
        (Polynomial.X + Polynomial.X * Polynomial.X + Polynomial.X * Polynomial.X) + pF, ?_⟩
    intro n m I U X s t _ _ hI hX
    set c := n + n * n + n * n with hc
    have hL := S7.L74_length I.graph U.a U.b
    obtain ⟨hInv, hDone, -, hq⟩ := OracleProg.loop_spec I.v (S7.step74 I.graph U.a U.b)
      (fun Z => S7.Inv74 U Z s t) (fun Z => DumpingProperties U Z)
      (fun Z Z' => S7.cnt74 U Z' < S7.cnt74 U Z) c
      (by
        intro Z hZ Z' hs
        simp only [S7.step74, OracleProg.eval_bind, OracleProg.eval_ask] at hs
        split_ifs at hs with h
        · simp only [OracleProg.eval_ret, Option.some.injEq] at hs
          rw [← hs, S7.updU1G_eq]
          have hp := Classical.choose_spec h
          rw [S7.app74_iff] at hp
          obtain ⟨h1, h2⟩ := S7.inv_step U hI hZ ⟨hZ.1, hp⟩
          exact ⟨h2, h1⟩
        · simp at hs)
      (by
        intro Z hZ hs
        simp only [S7.step74, OracleProg.eval_bind, OracleProg.eval_ask] at hs
        split_ifs at hs with h
        · simp at hs
        · refine ⟨hZ.1, fun p q hpq => ⟨hZ.1.1.2.2.2 p q hpq, ?_⟩⟩
          by_contra hlt
          exact h ⟨(p, q), (S7.app74_iff U Z (p, q)).2
            ⟨hpq, hZ.1.1.2.2.2 p q hpq, lt_of_not_ge hlt⟩⟩)
      (by
        intro Z _
        simp only [S7.step74, OracleProg.queries_bind, OracleProg.eval_ask,
          OracleProg.queries_ask, hL]
        split_ifs <;> simp only [OracleProg.queries_ret] <;> omega)
      (n * n + 1) X hX
      (by
        intro f len hf0 hchain
        have key : ∀ i, i ≤ len → S7.cnt74 U (f i) + i ≤ S7.cnt74 U (f 0) := by
          intro i
          induction i with
          | zero => intro _; simp
          | succ i ih =>
            intro hi
            have := hchain i (by omega)
            have := ih (by omega)
            omega
        have hb := S7.cnt74_le U (f 0)
        have := key len le_rfl
        omega)
    set Z := (OracleProg.loop (S7.step74 I.graph U.a U.b) (n * n + 1) X).eval I.v with hZ
    have hpre : (IsHeightOne U Z ∧ ∃ k i l j : Fin n, [k, i, l, j].Nodup ∧ Resents U Z k i ∧
        Resents U Z l j ∧ I.v j (Z j) < I.v j (Dset U Z j ∪ U.a j k) ∧
        I.v i (Z i) < I.v i (Dset U Z i ∪ U.a i l)) ∨
        ∃ s' t' k' l' : Fin n, S7.PD74 U Z s' t' := by
      by_cases h61 : ∃ k i l j : Fin n, [k, i, l, j].Nodup ∧ Resents U Z k i ∧
          Resents U Z l j ∧ I.v j (Z j) < I.v j (Dset U Z j ∪ U.a j k) ∧
          I.v i (Z i) < I.v i (Dset U Z i ∪ U.a i l)
      · exact Or.inl ⟨hInv.1, h61⟩
      · exact Or.inr ⟨s, t, s, s, hDone, hInv.2.1, hInv.2.2.1, hInv.2.2.2, h61⟩
    obtain ⟨hE, hcF⟩ := hF n m I U Z hI hpre
    refine ⟨by simpa using hE, ?_⟩
    have hcle : c ≤ (n + m) + (n + m) * (n + m) + (n + m) * (n + m) := by
      have h1 : n ≤ n + m := by omega
      have h2 : n * n ≤ (n + m) * (n + m) := Nat.mul_le_mul h1 h1
      omega
    have hfinal : (n * n + 1) * c + pF.eval (n + m) ≤
        ((Polynomial.X * Polynomial.X + 1) *
          (Polynomial.X + Polynomial.X * Polynomial.X + Polynomial.X * Polynomial.X) + pF).eval
          (n + m) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one]
      have h1 : n ≤ n + m := by omega
      have h2 : n * n ≤ (n + m) * (n + m) := Nat.mul_le_mul h1 h1
      have := Nat.mul_le_mul (show n * n + 1 ≤ (n + m) * (n + m) + 1 by omega) hcle
      omega
    rw [OracleProg.queries_bind]
    exact le_trans (add_le_add hq hcF) hfinal
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists h4) ?_
  intro n m I U X _ ⟨hH, s, t, hsupp, hs, htc⟩
  exact ⟨s, t, s, s, hH, hsupp, hs, htc⟩
