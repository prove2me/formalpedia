-- Prove2me | solution 1 for EFXMultigraph.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:45:38.455596+00:00
-- url     : https://prove2.me/submissions/e834b6ea-3fa5-407e-8f22-fe4434fd2818

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S2

variable {n m : ℕ}

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp [Multigraph.Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro h
  exact Γ.loopless g (h ▸ Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_sub_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg
  simp only [Multigraph.Eij, Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [hg]; exact Sym2.mem_mk_left i j

lemma mem_Eij_of_mem_E (Γ : Multigraph n m) {i j : Fin n} {g : Fin m} (hij : i ≠ j)
    (hi : g ∈ Γ.E i) (hj : g ∈ Γ.E j) : g ∈ Γ.Eij i j := by
  simp only [Multigraph.Eij, Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
  exact (Sym2.mem_and_mem_iff hij).1 ⟨hi, hj⟩

lemma Eij_disj (Γ : Multigraph n m) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hjk (Sym2.congr_right.1 (h1.symm.trans h2))

lemma Eij_inter_E_of_ne (Γ : Multigraph n m) {i j k : Fin n} (hk : k ≠ i) (hk' : k ≠ j) :
    Disjoint (Γ.Eij i j) (Γ.E k) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rw [h1] at h2
  rcases Sym2.mem_iff.1 h2 with h | h
  · exact hk h
  · exact hk' h

variable {I : MultigraphInstance n m}

lemma a_sub (U : UnitBundles I) (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left

lemma b_sub (U : UnitBundles I) (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right

lemma a_sub' (U : UnitBundles I) (i j : Fin n) : U.a i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact a_sub U i j

lemma b_sub' (U : UnitBundles I) (i j : Fin n) : U.b i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact b_sub U i j

lemma mono (I : MultigraphInstance n m) (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) :
    I.v i S ≤ I.v i T := I.mono i S T h

lemma v_of_disj (I : MultigraphInstance n m) (i : Fin n) {S : Finset (Fin m)} (T : Finset (Fin m))
    (h : Disjoint S (I.graph.E i)) : I.v i S ≤ I.v i T := by
  rw [I.supported i S, Finset.disjoint_iff_inter_eq_empty.1 h]
  exact mono I i (Finset.empty_subset _)

/-- For agent `i`, `a_{i,j}` is the most valuable of the four unit bundles of `E_{i,j}`. -/
lemma le_aij (U : UnitBundles I) (i j : Fin n) :
    I.v i (U.a j i) ≤ I.v i (U.a i j) ∧ I.v i (U.b j i) ≤ I.v i (U.a i j) ∧
    I.v i (U.b i j) ≤ I.v i (U.a i j) := by
  have h := U.balanced i j
  have h2 := U.a_ge_b i j
  refine ⟨le_trans (le_max_left _ _) h.1, le_trans (le_max_right _ _) h.1, h2⟩

lemma bij_le (U : UnitBundles I) (i j : Fin n) :
    I.v i (U.b i j) ≤ I.v i (U.a j i) ∧ I.v i (U.b i j) ≤ I.v i (U.b j i) := by
  have h := (U.balanced i j).2
  exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩

lemma a_self (U : UnitBundles I) (i : Fin n) : U.a i i = ∅ :=
  Finset.subset_empty.1 (Eij_self I.graph i ▸ a_sub U i i)

lemma b_self (U : UnitBundles I) (i : Fin n) : U.b i i = ∅ :=
  Finset.subset_empty.1 (Eij_self I.graph i ▸ b_sub U i i)

/-- In an orientation, the allocated goods of `E_{i,j}` are those held by `i` or `j`. -/
lemma alloc_Eij {X : Alloc n m} (hO : ∀ k, X k ⊆ I.graph.E k) {i j : Fin n} {g : Fin m}
    (hg : g ∈ I.graph.Eij i j) (ha : g ∈ allocated X) : g ∈ X i ∨ g ∈ X j := by
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
  obtain ⟨k, hk⟩ := ha
  by_cases hki : k = i
  · subst hki; exact Or.inl hk
  by_cases hkj : k = j
  · subst hkj; exact Or.inr hk
  exact absurd (hO k hk) (Finset.disjoint_left.1 (Eij_inter_E_of_ne I.graph hki hkj) hg)

lemma mem_allocated {X : Alloc n m} {i : Fin n} {g : Fin m} (h : g ∈ X i) : g ∈ allocated X := by
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, h⟩

lemma holds_cases {U : UnitBundles I} {X : Alloc n m} (hU : IsUnitary U X) (i j : Fin n)
    (hij : j ≠ i) :
    X i ∩ I.graph.Eij i j = U.a i j ∨ X i ∩ I.graph.Eij i j = U.b j i ∨
      X i ∩ I.graph.Eij i j = ∅ := (hU i).1 j hij

/-- Lemma 2.5. -/
lemma lemma25 (U : UnitBundles I) (X : Alloc n m) (hX : IsOrientation I.graph X ∧ IsUnitary U X)
    (i j : Fin n) : I.v j (U.b i j) ≤ I.v j (X j) ∧ I.v j (U.b j i) ≤ I.v j (X j) := by
  obtain ⟨⟨_, hO⟩, hU⟩ := hX
  have h2 : I.v j (U.b j i) ≤ I.v j (U.b i j) := (bij_le U j i).2
  suffices h1 : I.v j (U.b i j) ≤ I.v j (X j) from ⟨h1, le_trans h2 h1⟩
  by_cases hij : i = j
  · subst hij; rw [b_self]; exact mono I _ (Finset.empty_subset _)
  have hbal : I.v j (U.b i j) ≤ I.v j (U.a j i) := (le_aij U j i).2.1
  rcases holds_cases hU j i hij with h | h | h
  · -- X_j ∩ E_{j,i} = a_{j,i}
    calc I.v j (U.b i j) ≤ I.v j (U.a j i) := hbal
      _ ≤ I.v j (X j) := mono I j (h ▸ Finset.inter_subset_left)
  · exact mono I j (h ▸ Finset.inter_subset_left)
  · -- j holds nothing of E_{i,j}
    have hXjE : ∀ g ∈ I.graph.Eij i j, g ∈ allocated X → g ∈ X i := by
      intro g hg ha
      rcases alloc_Eij hO hg ha with h' | h'
      · exact h'
      · have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨h', (Eij_comm _ _ _) ▸ hg⟩
        rw [h] at this; simp at this
    have hunit : ∀ B, U.IsUnit B → Disjoint B (allocated X) → I.v j B ≤ I.v j (X j) := (hU j).2
    rcases holds_cases hU i j (Ne.symm hij) with h' | h' | h'
    · -- i holds a_{i,j}: b_{i,j} is unallocated
      apply hunit _ ⟨i, j, hij, Or.inr rfl⟩
      rw [Finset.disjoint_left]
      intro g hgb ha
      have hgi := hXjE g (b_sub U i j hgb) ha
      have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgi, b_sub U i j hgb⟩
      rw [h'] at this
      exact Finset.disjoint_left.1 (U.disjoint i j) this hgb
    · -- i holds b_{j,i}: a_{j,i} is unallocated
      refine le_trans hbal (hunit _ ⟨j, i, Ne.symm hij, Or.inl rfl⟩ ?_)
      rw [Finset.disjoint_left]
      intro g hga ha
      have hgE : g ∈ I.graph.Eij i j := Eij_comm I.graph j i ▸ a_sub U j i hga
      have hgi := hXjE g hgE ha
      have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgi, hgE⟩
      rw [h'] at this
      exact Finset.disjoint_left.1 (U.disjoint j i) hga this
    · -- E_{i,j} completely unallocated
      apply hunit _ ⟨i, j, hij, Or.inr rfl⟩
      rw [Finset.disjoint_left]
      intro g hgb ha
      have hgi := hXjE g (b_sub U i j hgb) ha
      have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgi, b_sub U i j hgb⟩
      rw [h'] at this; simp at this

end EFXMultigraph.S2

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsOrientation I.graph X ∧ IsUnitary U X) (i j : Fin n) :
    I.v j (U.b i j) ≤ I.v j (X j) ∧ I.v j (U.b j i) ≤ I.v j (X j) :=
  EFXMultigraph.S2.lemma25 U X hX i j
