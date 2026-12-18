-- Prove2me | solution 1 for EFXMultigraph.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:10.022707+00:00
-- url     : https://prove2.me/submissions/717433f1-31a1-47db-8550-963f5fd666dd

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5H

open EFXMultigraph

variable {n m : ℕ}

lemma mem_Eij (Γ : Multigraph n m) (i j : Fin n) (g : Fin m) :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by
  simp [Multigraph.Eij]

lemma mem_E (Γ : Multigraph n m) (i : Fin n) (g : Fin m) : g ∈ Γ.E i ↔ i ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp only [mem_Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g; simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_subset_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left _ _

lemma Eij_subset_E' (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E j := by
  rw [Eij_comm]; exact Eij_subset_E Γ j i

lemma Eij_disj (Γ : Multigraph n m) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_Eij] at h1 h2; rw [h1] at h2
  rcases Sym2.eq_iff.1 h2 with ⟨_, h⟩ | ⟨h, h'⟩
  · exact hjk h
  · exact hjk (h'.trans h)

lemma E_disj_Eij (Γ : Multigraph n m) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    Disjoint (Γ.E i) (Γ.Eij j k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_E] at h1; rw [mem_Eij] at h2; rw [h2] at h1
  rcases Sym2.mem_iff.1 h1 with h | h
  · exact hij h
  · exact hik h

lemma Eij_inter_eq (Γ : Multigraph n m) {i j k l : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ Γ.Eij k l) : s(i, j) = s(k, l) := by
  rw [mem_Eij] at h1 h2; rw [← h1, ← h2]

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = Finset.univ.biUnion (Γ.Eij i) := by
  ext g; simp only [mem_E, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_Eij]
  constructor
  · intro h; exact ⟨Sym2.Mem.other h, (Sym2.other_spec h).symm⟩
  · rintro ⟨j, hj⟩; rw [hj]; exact Sym2.mem_mk_left _ _

section Val

variable {α : Type*} [DecidableEq α]

lemma cancel_union {v : Finset α → ℝ} (hc : IsCancelable v) {S T : Finset α} :
    ∀ (R : Finset α), Disjoint R (S ∪ T) → v S ≤ v T → v (S ∪ R) ≤ v (T ∪ R) := by
  intro R
  induction R using Finset.induction_on with
  | empty => intro _ h; simpa using h
  | insert g R hg ih =>
    intro hd h
    have hd' : Disjoint R (S ∪ T) := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hd
    have h1 := ih hd' h
    have hgS : g ∉ S ∪ T := Finset.disjoint_left.1 hd (Finset.mem_insert_self _ _)
    by_contra hlt
    push Not at hlt
    have e1 : S ∪ insert g R = insert g (S ∪ R) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have e2 : T ∪ insert g R = insert g (T ∪ R) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [e1, e2] at hlt
    have hg' : g ∉ (S ∪ R) ∪ (T ∪ R) := by
      simp only [Finset.mem_union, not_or] at hgS ⊢; exact ⟨⟨hgS.1, hg⟩, hgS.2, hg⟩
    have := hc (S ∪ R) (T ∪ R) g hg' hlt
    linarith

lemma obs21 {v : Finset α → ℝ} (hc : IsCancelable v) {S T Q R : Finset α}
    (hST : v S ≤ v T) (hQR : v Q ≤ v R) (hd : Disjoint (S ∪ T) (Q ∪ R)) :
    v (S ∪ Q) ≤ v (T ∪ R) := by
  have h1 : v (S ∪ Q) ≤ v (T ∪ Q) :=
    cancel_union hc Q (Finset.disjoint_of_subset_left Finset.subset_union_left hd.symm) hST
  have h2 : v (Q ∪ T) ≤ v (R ∪ T) :=
    cancel_union hc T (Finset.disjoint_of_subset_left Finset.subset_union_right hd) hQR
  rw [Finset.union_comm Q T, Finset.union_comm R T] at h2
  linarith

lemma sum_le {ι : Type*} [DecidableEq ι] {v : Finset α → ℝ} (hc : IsCancelable v)
    (f g : ι → Finset α) :
    ∀ (s : Finset ι), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i ∪ g i) (f j ∪ g j)) →
      (∀ i ∈ s, v (f i) ≤ v (g i)) → v (s.biUnion f) ≤ v (s.biUnion g) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a s ha ih =>
    intro hd h
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    apply obs21 hc (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_biUnion] at hx'
    rcases hx' with ⟨j, hj, hxj⟩ | ⟨j, hj, hxj⟩ <;>
    · have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact Finset.disjoint_left.1 (hd a (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) hne) hx (by simp [hxj])

end Val

variable (I : MultigraphInstance n m)

lemma v_inter_E (i : Fin n) (S : Finset (Fin m)) : I.v i S = I.v i (S ∩ I.graph.E i) :=
  I.supported i S

lemma v_mono (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T :=
  I.mono i S T h

lemma comp_le (hI : I.Cancelable) (p : Fin n) (S T : Finset (Fin m))
    (h : ∀ q, I.v p (S ∩ I.graph.Eij p q) ≤ I.v p (T ∩ I.graph.Eij p q)) :
    I.v p S ≤ I.v p T := by
  have hS : S ∩ I.graph.E p = Finset.univ.biUnion (fun q => S ∩ I.graph.Eij p q) := by
    rw [E_eq_biUnion, Finset.inter_biUnion]
  have hT : T ∩ I.graph.E p = Finset.univ.biUnion (fun q => T ∩ I.graph.Eij p q) := by
    rw [E_eq_biUnion, Finset.inter_biUnion]
  rw [v_inter_E I p S, v_inter_E I p T, hS, hT]
  apply sum_le (hI p) _ _ _ _ (fun q _ => h q)
  intro i _ j _ hij
  exact Finset.disjoint_of_subset_left (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right)
    (Finset.disjoint_of_subset_right (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right) (Eij_disj I.graph p hij))

variable {I} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left
lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right
lemma E_sdiff_a (i j : Fin n) : I.graph.Eij i j \ U.a i j = U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_left]; exact (U.disjoint i j).symm.sdiff_eq_left
lemma E_sdiff_b (i j : Fin n) : I.graph.Eij i j \ U.b i j = U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_right]; exact (U.disjoint i j).sdiff_eq_left

lemma le_a_ij (i j : Fin n) :
    I.v i (U.a j i) ≤ I.v i (U.a i j) ∧ I.v i (U.b j i) ≤ I.v i (U.a i j) ∧
      I.v i (U.b i j) ≤ I.v i (U.a i j) := by
  have h := U.balanced i j
  refine ⟨le_trans (le_max_left _ _) h.1, le_trans (le_max_right _ _) h.1, U.a_ge_b i j⟩

lemma b_le_ji (i j : Fin n) :
    I.v i (U.b i j) ≤ I.v i (U.a j i) ∧ I.v i (U.b i j) ≤ I.v i (U.b j i) := by
  have h := (U.balanced i j).2
  exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩

variable {U}

lemma orient_mem {X : Alloc n m} (hO : IsOrientation I.graph X) {i j l : Fin n} {g : Fin m}
    (hg : g ∈ I.graph.Eij i j) (hl : g ∈ X l) : l = i ∨ l = j := by
  by_contra h
  push Not at h
  exact Finset.disjoint_left.1 (E_disj_Eij I.graph h.1 h.2) (hO.2 l hl) hg

lemma inter_empty_of_ne {X : Alloc n m} (hO : IsOrientation I.graph X) {i j l : Fin n}
    (hi : l ≠ i) (hj : l ≠ j) : X l ∩ I.graph.Eij i j = ∅ := by
  ext g; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hl hg; rcases orient_mem hO hg hl with h | h <;> contradiction

lemma disj_alloc_iff {X : Alloc n m} {B : Finset (Fin m)} :
    Disjoint B (allocated X) ↔ ∀ l, Disjoint B (X l) := by
  simp [allocated, Finset.disjoint_biUnion_right]

lemma unalloc_of {X : Alloc n m} (hO : IsOrientation I.graph X) {i j : Fin n}
    {B : Finset (Fin m)} (hB : B ⊆ I.graph.Eij i j) (hi : Disjoint B (X i))
    (hj : Disjoint B (X j)) : Disjoint B (allocated X) := by
  rw [disj_alloc_iff]; intro l
  by_cases hli : l = i
  · subst hli; exact hi
  by_cases hlj : l = j
  · subst hlj; exact hj
  rw [Finset.disjoint_left]; intro g hgB hgl
  rcases orient_mem hO (hB hgB) hgl with h | h <;> contradiction

lemma isUnit_a {i j : Fin n} (h : i ≠ j) : U.IsUnit (U.a i j) := ⟨i, j, h, Or.inl rfl⟩
lemma isUnit_b {i j : Fin n} (h : i ≠ j) : U.IsUnit (U.b i j) := ⟨i, j, h, Or.inr rfl⟩

lemma b_le_X {X : Alloc n m} (hO : IsOrientation I.graph X) (hU : IsUnitary U X) (i j : Fin n) :
    I.v j (U.b i j) ≤ I.v j (X j) := by
  by_cases hij : i = j
  · subst hij
    have : U.b i i = ∅ := by
      have := b_sub U i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this
    rw [this]; exact I.mono _ _ _ (Finset.empty_subset _)
  rcases (hU j).1 i hij with h | h | h
  · -- X_j ∩ E_{j,i} = a_{j,i}
    have h1 : U.a j i ⊆ X j := by rw [← h]; exact Finset.inter_subset_left
    exact le_trans (le_a_ij U j i).2.1 (I.mono _ _ _ h1)
  · have h1 : U.b i j ⊆ X j := by
      have : X j ∩ I.graph.Eij j i = U.b i j := h
      rw [← this]; exact Finset.inter_subset_left
    exact I.mono _ _ _ h1
  · -- X_j ∩ E_{j,i} = ∅
    rcases (hU i).1 j (Ne.symm hij) with h' | h' | h'
    · -- X_i holds a_{i,j}: b_{i,j} unallocated
      apply (hU j).2 _ (isUnit_b hij)
      apply unalloc_of hO (b_sub U i j)
      · have : X i ∩ I.graph.Eij i j = U.a i j := h'
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ U.a i j := by rw [← this]; exact Finset.mem_inter.2 ⟨hgX, b_sub U i j hgb⟩
        exact Finset.disjoint_left.1 (U.disjoint i j) this hgb
      · have : X j ∩ I.graph.Eij j i = ∅ := h
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨hgX, by
          rw [Eij_comm]; exact b_sub U i j hgb⟩
        rw [h] at this; simp at this
    · -- X_i holds b_{j,i}: a_{j,i} unallocated
      have hu : I.v j (U.a j i) ≤ I.v j (X j) := by
        apply (hU j).2 _ (isUnit_a (Ne.symm hij))
        apply unalloc_of hO (a_sub U j i)
        · have : X j ∩ I.graph.Eij j i = ∅ := h
          rw [Finset.disjoint_left]; intro g hga hgX
          have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨hgX, a_sub U j i hga⟩
          rw [h] at this; simp at this
        · have : X i ∩ I.graph.Eij i j = U.b j i := h'
          rw [Finset.disjoint_left]; intro g hga hgX
          have : g ∈ U.b j i := by
            rw [← this]; exact Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact a_sub U j i hga⟩
          exact Finset.disjoint_left.1 (U.disjoint j i) hga this
      exact le_trans (le_a_ij U j i).2.1 hu
    · -- nothing allocated: b_{i,j} unallocated
      apply (hU j).2 _ (isUnit_b hij)
      apply unalloc_of hO (b_sub U i j)
      · have : X i ∩ I.graph.Eij i j = ∅ := h'
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgX, b_sub U i j hgb⟩
        rw [h'] at this; simp at this
      · have : X j ∩ I.graph.Eij j i = ∅ := h
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨hgX, by
          rw [Eij_comm]; exact b_sub U i j hgb⟩
        rw [h] at this; simp at this

lemma sub_of_holds {X : Alloc n m} {i j : Fin n} {B : Finset (Fin m)}
    (h : Holds I.graph X i j B) : B ⊆ X i := by
  rw [← h]; exact Finset.inter_subset_left

lemma resent_nonempty {X : Alloc n m} (hB : IsBasic U X) {x j : Fin n} (h : Resents U X x j) :
    (U.a j x).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hXj : X j = ∅ := by rw [hB.2.2.2 x j h, hne]
  obtain ⟨hxj, hlt⟩ := h
  rcases (hB.2.1 x).1 j (Ne.symm hxj) with h1 | h1 | h1
  · linarith [I.mono x _ _ (sub_of_holds h1)]
  · have hb : U.b j x = I.graph.Eij j x := by rw [← E_sdiff_a U j x, hne, Finset.sdiff_empty]
    have : U.a x j ⊆ X x := by
      intro g hg
      have : g ∈ U.b j x := by rw [hb, Eij_comm]; exact a_sub U x j hg
      exact sub_of_holds h1 this
    linarith [I.mono x _ _ this]
  · have hun : Disjoint (U.a x j) (allocated X) := by
      apply unalloc_of hB.1 (a_sub U x j)
      · rw [Finset.disjoint_left]; intro g hga hgX
        have : g ∈ X x ∩ I.graph.Eij x j := Finset.mem_inter.2 ⟨hgX, a_sub U x j hga⟩
        rw [show X x ∩ I.graph.Eij x j = ∅ from h1] at this; simp at this
      · rw [hXj]; exact Finset.disjoint_empty_right _
    linarith [(hB.2.1 x).2 _ (isUnit_a hxj) hun]

lemma resent_unique {X : Alloc n m} (hB : IsBasic U X) {x y j : Fin n} (hx : Resents U X x j)
    (hy : Resents U X y j) : x = y := by
  by_contra hxy
  have e : U.a j x = U.a j y := by rw [← hB.2.2.2 x j hx, ← hB.2.2.2 y j hy]
  obtain ⟨g, hg⟩ := resent_nonempty hB hx
  have h1 := a_sub U j x hg
  have h2 := a_sub U j y (e ▸ hg)
  exact Finset.disjoint_left.1 (Eij_disj I.graph j hxy) h1 h2

lemma resenter_not_resented {X : Alloc n m} (hH : IsHeightOne U X) {x j : Fin n}
    (h : Resents U X x j) : ¬ IsResented U X x := by
  rintro ⟨w, hw⟩; exact hH.2 w x j hw h

lemma resented_not_resenter {X : Alloc n m} (hH : IsHeightOne U X) {x j : Fin n}
    (h : Resents U X x j) (y : Fin n) : ¬ Resents U X j y := hH.2 x j y h

variable (U)

lemma mem_Aset_of_mem {X : Alloc n m} {q j : Fin n} {g : Fin m} (hg : g ∈ I.graph.Eij q j) :
    g ∈ Aset U X q ↔
      (j ≠ q ∧ X q ∩ I.graph.Eij q j = ∅ ∧ X j ∩ I.graph.Eij q j = ∅ ∧ g ∈ U.a q j) ∨
      (j ≠ q ∧ X q ∩ I.graph.Eij q j = ∅ ∧ (X j ∩ I.graph.Eij q j).Nonempty ∧ g ∉ X j) := by
  unfold Aset
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · rintro (⟨j', ⟨h1, h2, h3⟩, hga⟩ | ⟨j', ⟨h1, h2, h3⟩, hgE, hgX⟩)
    · have : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (Eij_disj I.graph q hne) (a_sub U q j' hga) hg
      subst this; exact Or.inl ⟨h1, h2, h3, hga⟩
    · have : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (Eij_disj I.graph q hne) hgE hg
      subst this; exact Or.inr ⟨h1, h2, h3, hgX⟩
  · rintro (⟨h1, h2, h3, hga⟩ | ⟨h1, h2, h3, hgX⟩)
    · exact Or.inl ⟨j, ⟨h1, h2, h3⟩, hga⟩
    · exact Or.inr ⟨j, ⟨h1, h2, h3⟩, hg, hgX⟩

lemma Aset_inter_empty {X : Alloc n m} {q j : Fin n} (hjq : j ≠ q)
    (hq : X q ∩ I.graph.Eij q j = ∅) (hj : X j ∩ I.graph.Eij q j = ∅) :
    Aset U X q ∩ I.graph.Eij q j = U.a q j := by
  ext g; simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hA, hg⟩
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩
    · exact h
    · rw [hj] at h; simp at h
  · intro ha
    have hg := a_sub U q j ha
    exact ⟨(mem_Aset_of_mem U hg).2 (Or.inl ⟨hjq, hq, hj, ha⟩), hg⟩

lemma Aset_inter_nonempty {X : Alloc n m} {q j : Fin n} (hjq : j ≠ q)
    (hq : X q ∩ I.graph.Eij q j = ∅) (hj : (X j ∩ I.graph.Eij q j).Nonempty) :
    Aset U X q ∩ I.graph.Eij q j = I.graph.Eij q j \ X j := by
  ext g; simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hA, hg⟩
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩
    · rw [h] at hj; simp at hj
    · exact ⟨hg, h⟩
  · rintro ⟨hg, hgX⟩
    exact ⟨(mem_Aset_of_mem U hg).2 (Or.inr ⟨hjq, hq, hj, hgX⟩), hg⟩

lemma Aset_inter_of_q {X : Alloc n m} {q j : Fin n} (hq : (X q ∩ I.graph.Eij q j).Nonempty) :
    Aset U X q ∩ I.graph.Eij q j = ∅ := by
  ext g; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hA hg
  rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩ <;>
  · rw [h] at hq; simp at hq

lemma Aset_subset_E (X : Alloc n m) (q : Fin n) : Aset U X q ⊆ I.graph.E q := by
  intro g hg
  unfold Aset at hg
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff] at hg
  rcases hg with ⟨j, -, h⟩ | ⟨j, -, h, -⟩
  · exact Eij_subset_E I.graph q j (a_sub U q j h)
  · exact Eij_subset_E I.graph q j h

lemma Aset_unalloc {X : Alloc n m} (hO : IsOrientation I.graph X) (q : Fin n) :
    Disjoint (Aset U X q) (allocated X) := by
  rw [disj_alloc_iff]; intro l
  rw [Finset.disjoint_left]; intro g hA hgl
  have hgE := Aset_subset_E U X q hA
  rw [E_eq_biUnion, Finset.mem_biUnion] at hgE
  obtain ⟨j, -, hg⟩ := hgE
  rcases orient_mem hO hg hgl with h | h
  · subst h
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩ <;>
    · have : g ∈ X l ∩ I.graph.Eij l j := Finset.mem_inter.2 ⟨hgl, hg⟩
      rw [h] at this; simp at this
  · subst h
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩
    · have : g ∈ X l ∩ I.graph.Eij q l := Finset.mem_inter.2 ⟨hgl, hg⟩
      rw [h] at this; simp at this
    · exact h hgl

lemma rule4_le {X' : Alloc n m}
    (hR4 : ∀ i j, i ≠ j →
      ∃ A B : Finset (Fin m), ((A = U.a i j ∧ B = U.b i j) ∨ (A = U.a j i ∧ B = U.b j i)) ∧
        ∀ l, X' l ∩ I.graph.Eij i j = ∅ ∨ X' l ∩ I.graph.Eij i j = A ∨
          X' l ∩ I.graph.Eij i j = B)
    (q j l : Fin n) : I.v q (X' l ∩ I.graph.Eij q j) ≤ I.v q (U.a q j) := by
  by_cases hqj : q = j
  · subst hqj; rw [Eij_self, Finset.inter_empty]; exact I.mono _ _ _ (Finset.empty_subset _)
  obtain ⟨A, B, hAB, hl⟩ := hR4 q j hqj
  have h := le_a_ij U q j
  rcases hl l with e | e | e <;> rw [e]
  · exact I.mono _ _ _ (Finset.empty_subset _)
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_refl _
    · exact h.1
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.2.2
    · exact h.2.1

end EFXMultigraph.S5H

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5L54

open EFXMultigraph EFXMultigraph.S5H

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

lemma covered {X' : Alloc n m} (hA : IsAllocation X') {i q l : Fin n} (hli : l ≠ i) (hlq : l ≠ q)
    (h : I.graph.Eij i q ⊆ X' i ∪ X' q) : X' l ∩ I.graph.Eij i q = ∅ := by
  ext g
  simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hgl hgE
  rcases Finset.mem_union.1 (h hgE) with h1 | h1
  · exact Finset.disjoint_left.1 (hA hli) hgl h1
  · exact Finset.disjoint_left.1 (hA hlq) hgl h1

lemma cover_of_holds {X' : Alloc n m} {i q : Fin n} {A B : Finset (Fin m)}
    (hA : Holds I.graph X' i q A) (hB : Holds I.graph X' q i B) (hc : I.graph.Eij i q ⊆ A ∪ B) :
    I.graph.Eij i q ⊆ X' i ∪ X' q := by
  intro g hg
  rcases Finset.mem_union.1 (hc hg) with h | h
  · exact Finset.mem_union_left _ (sub_of_holds hA h)
  · exact Finset.mem_union_right _ (sub_of_holds hB h)

lemma rule1_cover {X' : Alloc n m} {p r : Fin n}
    (h : ∃ A B : Finset (Fin m), ((A = U.a p r ∧ B = U.b p r) ∨ (A = U.a r p ∧ B = U.b r p)) ∧
      ((Holds I.graph X' p r A ∧ Holds I.graph X' r p B) ∨
        (Holds I.graph X' p r B ∧ Holds I.graph X' r p A))) :
    I.graph.Eij p r ⊆ X' p ∪ X' r := by
  obtain ⟨A, B, hAB, hH⟩ := h
  have hc : I.graph.Eij p r ⊆ A ∪ B := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (U.cover p r).ge
    · rw [Eij_comm]; exact (U.cover r p).ge
  rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cover_of_holds h1 h2 hc
  · exact cover_of_holds h1 h2 (by rw [Finset.union_comm]; exact hc)

lemma support_sub {X : Alloc n m} {s t : Fin n} (h : IsSupportPair U X s t) :
    X s ⊆ I.graph.Eij s t := by
  rcases h.2.2.2 with h | h <;> rw [h]
  · exact a_sub U s t
  · rw [Eij_comm]; exact b_sub U t s

lemma part1 (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DumpingStructure U X X' used) (p : Fin n) :
    I.v p (X p) ≤ I.v p (X' p) := by
  obtain ⟨⟨⟨hO, hU, -, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  by_cases hp : IsResented U X p
  · rw [hR5 p hp]
  apply comp_le I hI p
  intro q
  by_cases hqp : q = p
  · rw [hqp, Eij_self]; simp
  rcases (hU p).1 q hqp with h | h | h <;> dsimp only [Holds] at h <;> rw [h]
  · exact v_mono I p (Finset.subset_inter ((hR3 p hp).1 q (by rw [← h]; exact Finset.inter_subset_left)) (a_sub U p q))
  · rcases (hR3 p hp).2.1 q (by rw [← h]; exact Finset.inter_subset_left) with h2 | h2
    · exact le_trans (le_a_ij U p q).2.1 (v_mono I p (Finset.subset_inter h2 (a_sub U p q)))
    · exact v_mono I p (Finset.subset_inter h2 (by rw [Eij_comm]; exact b_sub U q p))
  · exact v_mono I p (Finset.empty_subset _)

lemma part2 (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DumpingStructure U X X' used) (q : Fin n)
    (hq : IsResented U X q) (i : Fin n) (hiq : i ≠ q) : ¬ StronglyEnvies I.v X' i q := by
  have h1 := part1 hI hX hd
  obtain ⟨⟨⟨hO, hU, -, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  obtain ⟨r, hr⟩ := hq
  rintro ⟨g, hg, hlt⟩
  rw [hR5 q ⟨r, hr⟩, hres r q hr] at hg hlt
  by_cases hir : i = r
  · rw [hir] at hlt
    have hf := (U.feasible q r).2
    have : I.v r ((U.a q r).erase g) ≤ I.v r (U.b q r) := by
      by_contra hc; exact hf ⟨g, hg, lt_of_not_ge hc⟩
    linarith [b_le_X hO hU q r, h1 r]
  · have hd0 : Disjoint ((U.a q r).erase g) (I.graph.E i) :=
      (E_disj_Eij I.graph hiq hir).symm.mono_left
        ((Finset.erase_subset g _).trans (a_sub U q r))
    have : I.v i ((U.a q r).erase g) = I.v i ∅ := by
      rw [I.supported, Finset.disjoint_iff_inter_eq_empty.1 hd0]
    have h2 := v_mono I i (Finset.empty_subset (X' i))
    linarith

lemma aset_bound {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DumpingStructure U X X' used) {q j l : Fin n}
    (hjq : j ≠ q) (hq : X q ∩ I.graph.Eij q j = ∅) (hlj : l ≠ j)
    (hqr : ∀ w, ¬ Resents U X q w) :
    I.v q (X' l ∩ I.graph.Eij q j) ≤ I.v q (Aset U X q ∩ I.graph.Eij q j) := by
  obtain ⟨⟨⟨hO, hU, -, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  by_cases hne : (X j ∩ I.graph.Eij q j).Nonempty
  · rw [Aset_inter_nonempty U hjq hq hne]
    rcases (hU j).1 q hjq.symm with h | h | h <;> dsimp only [Holds] at h
    · have hjnr : ¬ IsResented U X j := by
        rintro ⟨w, hw⟩
        obtain ⟨g, hg⟩ := hne
        rw [Finset.mem_inter] at hg
        have hga : g ∈ U.a j w := hres w j hw ▸ hg.1
        by_cases hwq : w = q
        · rw [hwq] at hw; exact hqr j hw
        · exact Finset.disjoint_left.1 (Eij_disj I.graph j hwq) (a_sub U j w hga)
            (by rw [Eij_comm]; exact hg.2)
      have hsub : U.a j q ⊆ X' j :=
        (hR3 j hjnr).1 q (by rw [← h]; exact Finset.inter_subset_left)
      apply v_mono I q
      intro g hg
      rw [Finset.mem_inter] at hg
      rw [Finset.mem_sdiff]
      refine ⟨hg.2, fun hgX => ?_⟩
      have hga : g ∈ U.a j q := by
        rw [← h]; exact Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact hg.2⟩
      exact Finset.disjoint_left.1 (hA' hlj) hg.1 (hsub hga)
    · have e : I.graph.Eij q j \ X j = U.a q j := by
        ext g
        simp only [Finset.mem_sdiff]
        constructor
        · rintro ⟨hgE, hgX⟩
          rw [← U.cover q j] at hgE
          rcases Finset.mem_union.1 hgE with hg | hg
          · exact hg
          · exfalso; apply hgX
            have : g ∈ X j ∩ I.graph.Eij j q := by rw [h]; exact hg
            exact (Finset.mem_inter.1 this).1
        · intro ha
          refine ⟨a_sub U q j ha, fun hgX => ?_⟩
          have : g ∈ U.b q j := by
            rw [← h]; exact Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact a_sub U q j ha⟩
          exact Finset.disjoint_left.1 (U.disjoint q j) ha this
      rw [e]; exact rule4_le U hR4 q j l
    · exfalso
      rw [Eij_comm I.graph q j, h] at hne
      simp at hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [Aset_inter_empty U hjq hq hne]; exact rule4_le U hR4 q j l

lemma part3 (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DumpingStructure U X X' used) (p q : Fin n)
    (hpq : Resents U X p q) : ¬ Envies I.v X' q p := by
  have hX0 := hX
  have hd0 := hd
  have hH := hX.1
  obtain ⟨⟨⟨hO, hU, hF, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  have hqres : IsResented U X q := ⟨p, hpq⟩
  have hpnr : ¬ IsResented U X p := resenter_not_resented hH hpq
  unfold Envies
  rw [not_lt, hR5 q hqres]
  refine le_trans ?_ (hDP p q hpq).2
  apply comp_le I hI q
  intro j
  by_cases hjq : j = q
  · rw [hjq, Eij_self]; simp
  by_cases hjp : j = p
  · rw [hjp]
    have h3 := ((hR3 p hpnr).2.2 q hqres).1 hpq
    dsimp only [Holds] at h3
    rw [Eij_comm I.graph q p, h3]
    apply v_mono I q
    exact Finset.subset_inter Finset.subset_union_left (by rw [Eij_comm]; exact b_sub U q p)
  · have hXq : X q ∩ I.graph.Eij q j = ∅ := by
      rw [(hDP p q hpq).1]
      exact Finset.disjoint_iff_inter_eq_empty.1
        ((Eij_disj I.graph q (Ne.symm hjp)).mono_left (a_sub U q p))
    exact le_trans (aset_bound hX0 hd0 hjq hXq (Ne.symm hjp) (fun w => hh p q w hpq))
      (v_mono I q (Finset.inter_subset_inter Finset.subset_union_right (subset_refl _)))

lemma part4a (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DumpingStructure U X X' used) (st : Fin n × Fin n)
    (hst : st ∈ used) (i : Fin n) (his : i ≠ st.1) : ¬ Envies I.v X' i st.1 := by
  have h1 := part1 hI hX hd
  have hX0 := hX
  have hd0 := hd
  have hH := hX.1
  obtain ⟨⟨⟨hO, hU, hF, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  obtain ⟨s, t⟩ := st
  dsimp only at his ⊢
  have hsp := hUsed _ hst
  have hXsE : X s ⊆ I.graph.Eij s t := support_sub hsp
  obtain ⟨hst', hsnr, htnr, hXs⟩ := hsp
  obtain ⟨h2a, h2b, h2c⟩ := hR2 _ hst
  dsimp only at h2a h2b h2c
  unfold Envies
  rw [not_lt]
  by_cases hit : i = t
  · rw [hit]
    have e : I.v t (X' s) = I.v t (X s) := by rw [I.supported t (X' s), h2b, ← I.supported]
    rw [e]
    refine le_trans ?_ (h1 t)
    have hnr : I.v t (U.a t s) ≤ I.v t (X t) := by
      by_contra hc; exact hsnr ⟨t, Ne.symm hst', lt_of_not_ge hc⟩
    rcases hXs with h | h <;> rw [h]
    · exact le_trans (le_a_ij U t s).1 hnr
    · exact le_trans (U.a_ge_b t s) hnr
  by_cases hir : IsResented U X i
  · obtain ⟨r, hr⟩ := hir
    by_cases hrs : r = s
    · rw [hrs] at hr; exact not_lt.1 (part3 hI hX0 hd0 s i hr)
    rw [hR5 i ⟨r, hr⟩]
    refine le_trans ?_ (hDP r i hr).2
    have hXi := hres r i hr
    have hrnr : ¬ IsResented U X r := resenter_not_resented hH hr
    apply comp_le I hI i
    intro j
    by_cases hji : j = i
    · rw [hji, Eij_self]; simp
    by_cases hjr : j = r
    · rw [hjr]
      have hcov : I.graph.Eij i r ⊆ X' i ∪ X' r := by
        apply cover_of_holds (A := U.a i r) (B := U.b i r)
        · show X' i ∩ _ = _
          rw [hR5 i ⟨r, hr⟩, hXi]; exact Finset.inter_eq_left.2 (a_sub U i r)
        · exact ((hR3 r hrnr).2.2 i ⟨r, hr⟩).1 hr
        · exact (U.cover i r).ge
      rw [covered hA' (Ne.symm his) (fun h => hrs h.symm) hcov]
      exact v_mono I i (Finset.empty_subset _)
    by_cases hjs : j = s
    · rw [hjs]
      have hXiE : X i ∩ I.graph.Eij i s = ∅ := by
        rw [hXi]
        exact Finset.disjoint_iff_inter_eq_empty.1
          ((Eij_disj I.graph i hrs).mono_left (a_sub U i r))
      have hXsE' : X s ∩ I.graph.Eij i s = ∅ := by
        rw [Eij_comm I.graph i s]
        exact Finset.disjoint_iff_inter_eq_empty.1
          ((Eij_disj I.graph s (fun h => hit h.symm)).mono_left hXsE)
      refine le_trans (rule4_le U hR4 i s s) (v_mono I i ?_)
      rw [← Aset_inter_empty U (Ne.symm his) hXiE hXsE']
      exact Finset.inter_subset_inter Finset.subset_union_right (subset_refl _)
    · have hXiE : X i ∩ I.graph.Eij i j = ∅ := by
        rw [hXi]
        exact Finset.disjoint_iff_inter_eq_empty.1
          ((Eij_disj I.graph i (fun h => hjr h.symm)).mono_left (a_sub U i r))
      exact le_trans (aset_bound hX0 hd0 hji hXiE (fun h => hjs h.symm) (fun w => hh r i w hr))
        (v_mono I i (Finset.inter_subset_inter Finset.subset_union_right (subset_refl _)))
  · apply comp_le I hI i
    intro q
    by_cases hqi : q = i
    · rw [hqi, Eij_self]; simp
    by_cases hqs : q = s
    · rw [hqs]
      obtain ⟨c1, c2⟩ := h2c i hir his hit
      dsimp only [Holds] at c1 c2
      rw [c1, Eij_comm I.graph i s, c2]; exact U.a_ge_b i s
    by_cases hqt : q = t
    · rw [hqt]
      have : X' s ∩ I.graph.Eij i t = ∅ := by
        ext g
        simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hg1 hg2
        have : g ∈ X' s ∩ I.graph.E t := Finset.mem_inter.2 ⟨hg1, Eij_subset_E' I.graph i t hg2⟩
        rw [h2b] at this
        have hg3 := hXsE (Finset.mem_inter.1 this).1
        rw [Eij_comm I.graph i t] at hg2
        rw [Eij_comm I.graph s t] at hg3
        exact Finset.disjoint_left.1 (Eij_disj I.graph t (fun h => his h.symm)) hg3 hg2
      rw [this]; exact v_mono I i (Finset.empty_subset _)
    by_cases hqr : IsResented U X q
    · obtain ⟨r, hr⟩ := hqr
      by_cases hri : r = i
      · rw [hri] at hr
        have hcov : I.graph.Eij i q ⊆ X' i ∪ X' q := by
          apply cover_of_holds (A := U.b q i) (B := U.a q i)
          · exact ((hR3 i hir).2.2 q ⟨i, hr⟩).1 hr
          · show X' q ∩ _ = _
            rw [hR5 q ⟨i, hr⟩, hres i q hr]; exact Finset.inter_eq_left.2 (a_sub U q i)
          · rw [Finset.union_comm, Eij_comm]; exact (U.cover q i).ge
        rw [covered hA' (Ne.symm his) (fun h => hqs h.symm) hcov]
        exact v_mono I i (Finset.empty_subset _)
      · have c := ((hR3 i hir).2.2 q ⟨r, hr⟩).2 r hr hri
        dsimp only [Holds] at c
        rw [c]; exact rule4_le U hR4 i q s
    · have hcov := rule1_cover (U := U) (hR1 i q (Ne.symm hqi) hir hqr)
      rw [covered hA' (Ne.symm his) (fun h => hqs h.symm) hcov]
      exact v_mono I i (Finset.empty_subset _)

lemma part4b (hI : I.Cancelable) {X X' : Alloc n m} {used : Finset (Fin n × Fin n)}
    (hX : DumpingProperties U X) (hd : DumpingStructure U X X' used) (st : Fin n × Fin n)
    (hst : st ∈ used) (j : Fin n) (hjs : j ≠ st.1) : ¬ StronglyEnvies I.v X' st.1 j := by
  by_cases hjr : IsResented U X j
  · exact part2 hI hX hd j hjr st.1 (Ne.symm hjs)
  obtain ⟨⟨⟨hO, hU, hF, hres⟩, hh⟩, hDP⟩ := hX
  obtain ⟨hA', hC', hUsed, hR1, hR2, hR3, hR4, hUn, hR5⟩ := hd
  obtain ⟨s, t⟩ := st
  dsimp only at hjs ⊢
  have hsp := hUsed _ hst
  have hXsE : X s ⊆ I.graph.Eij s t := support_sub hsp
  obtain ⟨hst', hsnr, htnr, hXs⟩ := hsp
  obtain ⟨h2a, h2b, h2c⟩ := hR2 _ hst
  dsimp only at h2a h2b h2c
  have hXsub : X s ⊆ X' s := by
    intro g hg
    have : g ∈ X s ∩ I.graph.E t := Finset.mem_inter.2 ⟨hg, Eij_subset_E' I.graph s t (hXsE hg)⟩
    rw [← h2b] at this; exact (Finset.mem_inter.1 this).1
  let R' := Finset.univ.filter (fun q => IsResented U X q ∧ ¬ Resents U X s q)
  let W := R'.biUnion (fun q => U.a s q)
  have key1 : I.v s (X' j) ≤ I.v s (U.a s j ∪ W) := by
    apply comp_le I hI s
    intro q
    by_cases hqj : q = j
    · rw [hqj]
      exact le_trans (rule4_le U hR4 s j j)
        (v_mono I s (Finset.subset_inter Finset.subset_union_left (a_sub U s j)))
    by_cases hqR : q ∈ R'
    · refine le_trans (rule4_le U hR4 s q j) (v_mono I s (Finset.subset_inter ?_ (a_sub U s q)))
      exact (Finset.subset_biUnion_of_mem (fun q => U.a s q) hqR).trans Finset.subset_union_right
    suffices hc : I.graph.Eij s q ⊆ X' s ∪ X' q by
      rw [covered hA' hjs (Ne.symm hqj) hc]; exact v_mono I s (Finset.empty_subset _)
    by_cases hqs : q = s
    · rw [hqs, Eij_self]; exact Finset.empty_subset _
    by_cases hqt : q = t
    · rw [hqt]
      intro g hg
      by_cases hgX : g ∈ X s
      · exact Finset.mem_union_left _ (hXsub hgX)
      · have : g ∈ X' t ∩ I.graph.Eij t s := by
          rw [h2a]; exact Finset.mem_sdiff.2 ⟨hg, hgX⟩
        exact Finset.mem_union_right _ (Finset.mem_inter.1 this).1
    by_cases hqr : IsResented U X q
    · have hsq : Resents U X s q := by
        by_contra hc
        exact hqR (Finset.mem_filter.2 ⟨Finset.mem_univ _, hqr, hc⟩)
      apply cover_of_holds (A := U.b q s) (B := U.a q s)
      · exact ((hR3 s hsnr).2.2 q hqr).1 hsq
      · show X' q ∩ _ = _
        rw [hR5 q hqr, hres s q hsq]; exact Finset.inter_eq_left.2 (a_sub U q s)
      · rw [Finset.union_comm, Eij_comm]; exact (U.cover q s).ge
    · obtain ⟨c1, c2⟩ := h2c q hqr hqs hqt
      apply cover_of_holds c2 c1
      rw [Finset.union_comm, Eij_comm]; exact (U.cover q s).ge
  have key2 : I.v s (U.a s j ∪ W) ≤ I.v s (X s ∪ W) := by
    apply cancel_union (hI s) W
    · rw [Finset.disjoint_biUnion_left]
      intro q hq
      obtain ⟨hqr, -⟩ := (Finset.mem_filter.1 hq).2
      have hqj : q ≠ j := fun h => hjr (h ▸ hqr)
      have hqt : q ≠ t := fun h => htnr (h ▸ hqr)
      rw [Finset.disjoint_union_right]
      exact ⟨((Eij_disj I.graph s hqj).mono_left (a_sub U s q)).mono_right (a_sub U s j),
        ((Eij_disj I.graph s hqt).mono_left (a_sub U s q)).mono_right hXsE⟩
    · by_contra hc; exact hjr ⟨s, Ne.symm hjs, lt_of_not_ge hc⟩
  have key3 : X s ∪ W ⊆ X' s := by
    refine Finset.union_subset hXsub (Finset.biUnion_subset.2 ?_)
    intro q hq
    obtain ⟨⟨r, hr⟩, hns⟩ := (Finset.mem_filter.1 hq).2
    have hrs : r ≠ s := fun h => hns (h ▸ hr)
    exact sub_of_holds (((hR3 s hsnr).2.2 q ⟨r, hr⟩).2 r hr hrs)
  rintro ⟨g, hg, hlt⟩
  have := v_mono I s (Finset.erase_subset g (X' j))
  linarith [key1, key2, v_mono I s key3]

end EFXMultigraph.S5L54

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (X' : Alloc n m) (used : Finset (Fin n × Fin n))
    (hX : DumpingProperties U X) (hdump : DumpingStructure U X X' used) :
    (∀ p, I.v p (X p) ≤ I.v p (X' p)) ∧
    (∀ q, IsResented U X q → ∀ i, i ≠ q → ¬ StronglyEnvies I.v X' i q) ∧
    (∀ p q, Resents U X p q → ¬ Envies I.v X' q p) ∧
    (∀ st ∈ used, (∀ i, i ≠ st.1 → ¬ Envies I.v X' i st.1) ∧
      ∀ j, j ≠ st.1 → ¬ StronglyEnvies I.v X' st.1 j) :=
  ⟨fun p => S5L54.part1 hI hX hdump p,
   fun q hq i hiq => S5L54.part2 hI hX hdump q hq i hiq,
   fun p q h => S5L54.part3 hI hX hdump p q h,
   fun st hst => ⟨fun i hi => S5L54.part4a hI hX hdump st hst i hi,
     fun j hj => S5L54.part4b hI hX hdump st hst j hj⟩⟩
