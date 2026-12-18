-- Prove2me | solution 1 for EFXMultigraph.caseD_noResent_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:14:39.662432+00:00
-- url     : https://prove2.me/submissions/fc9fee86-5317-4ff3-ad24-7452b7fd5fe2

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_fa.hex_7f.Thm_EFXMultigraph_lemma_7_4

set_option autoImplicit false

open Classical

namespace EFXMultigraph.EAH

open EFXMultigraph

variable {n m : ℕ}

/-! ## Multigraph facts -/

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

/-- Two "edge classes" `E_{a,b}` and `E_{c,d}` sharing a good have the same endpoints. -/
lemma Eij_inter_eq (Γ : Multigraph n m) {i j k l : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ Γ.Eij k l) : s(i, j) = s(k, l) := by
  rw [mem_Eij] at h1 h2; rw [← h1, ← h2]

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = Finset.univ.biUnion (Γ.Eij i) := by
  ext g; simp only [mem_E, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_Eij]
  constructor
  · intro h; exact ⟨Sym2.Mem.other h, (Sym2.other_spec h).symm⟩
  · rintro ⟨j, hj⟩; rw [hj]; exact Sym2.mem_mk_left _ _

/-! ## Cancelable valuations -/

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

/-! ## Instances -/

variable (I : MultigraphInstance n m)

lemma v_inter_E (i : Fin n) (S : Finset (Fin m)) : I.v i S = I.v i (S ∩ I.graph.E i) :=
  I.supported i S

lemma v_mono (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T :=
  I.mono i S T h

/-- Componentwise comparison over the edge classes at agent `p`. -/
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

/-! ## Unit bundle facts -/

variable {I} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left
lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right
lemma E_sdiff_a (i j : Fin n) : I.graph.Eij i j \ U.a i j = U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_left]; exact (U.disjoint i j).symm.sdiff_eq_left
lemma E_sdiff_b (i j : Fin n) : I.graph.Eij i j \ U.b i j = U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_right]; exact (U.disjoint i j).sdiff_eq_left

/-- Every unit bundle of `E_{i,j}` is worth at most `a_{i,j}` to agent `i`. -/
lemma le_a_ij (i j : Fin n) :
    I.v i (U.a j i) ≤ I.v i (U.a i j) ∧ I.v i (U.b j i) ≤ I.v i (U.a i j) ∧
      I.v i (U.b i j) ≤ I.v i (U.a i j) := by
  have h := U.balanced i j
  refine ⟨le_trans (le_max_left _ _) h.1, le_trans (le_max_right _ _) h.1, U.a_ge_b i j⟩

lemma b_le_ji (i j : Fin n) :
    I.v i (U.b i j) ≤ I.v i (U.a j i) ∧ I.v i (U.b i j) ≤ I.v i (U.b j i) := by
  have h := (U.balanced i j).2
  exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩


/-! ## Allocation facts -/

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

/-- Lemma 2.5, first part: in a unitary orientation `X_j ⪰_j b_{i,j}`. -/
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

/-! ## The set `A_q(X)` restricted to `E_{q,j}` -/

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

/-- Observation 3.2, first part: `A_q(X)` is unallocated in an orientation. -/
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

/-! ## Rule 4 bound -/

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

end EFXMultigraph.EAH

namespace EFXMultigraph.EANR

open EFXMultigraph EFXMultigraph.EAH

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

/-- The bundle given to the empty agent `s`: a bundle of `E_{s,t}` disjoint from `X_t`. -/
noncomputable def newB (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (s t : Fin n) : Finset (Fin m) :=
  if X t ∩ Γ.Eij t s = a t s then b t s else a s t

noncomputable def newX (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (s t : Fin n) : Alloc n m :=
  Function.update X s (newB Γ a b X s t)

section
variable {X : Alloc n m} {s t : Fin n} (hX : IsHeightOne U X) (hno : ∀ x y, ¬ Resents U X x y)
  (hst : s ≠ t) (hs : X s = ∅)
include hX hno hst hs


lemma B_sub : (newB I.graph U.a U.b X s t) ⊆ I.graph.Eij s t := by
  unfold newB; split_ifs
  · rw [Eij_comm]; exact b_sub U t s
  · exact a_sub U s t

lemma B_form : (newB I.graph U.a U.b X s t) = U.a s t ∨ (newB I.graph U.a U.b X s t) = U.b t s := by
  unfold newB; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma B_disj_t : Disjoint (newB I.graph U.a U.b X s t) (X t) := by
  have hU := (hX.1.2.1 t).1 s hst
  rw [Finset.disjoint_iff_inter_eq_empty]
  have hsub := B_sub hX hno hst hs
  have : (newB I.graph U.a U.b X s t) ∩ X t = (newB I.graph U.a U.b X s t) ∩ (X t ∩ I.graph.Eij t s) := by
    ext g; simp only [Finset.mem_inter]; constructor
    · intro hg; exact ⟨hg.1, hg.2, by rw [Eij_comm]; exact hsub hg.1⟩
    · intro hg; exact ⟨hg.1, hg.2.1⟩
  rw [this]
  unfold newB
  split_ifs with h
  · rw [h, Finset.inter_comm]; exact Finset.disjoint_iff_inter_eq_empty.1 (U.disjoint t s)
  · rcases hU with h' | h' | h' <;> dsimp only [Holds] at h'
    · exact absurd h' h
    · rw [h']; exact Finset.disjoint_iff_inter_eq_empty.1 (U.disjoint s t)
    · rw [h', Finset.inter_empty]

lemma X'_s : (newX I.graph U.a U.b X s t) s = (newB I.graph U.a U.b X s t) := by unfold newX; rw [Function.update_self]
lemma X'_o {x : Fin n} (hx : x ≠ s) : (newX I.graph U.a U.b X s t) x = X x := by
  unfold newX; rw [Function.update_of_ne hx]

lemma improve (x : Fin n) : I.v x (X x) ≤ I.v x ((newX I.graph U.a U.b X s t) x) := by
  by_cases hx : x = s
  · subst hx; rw [hs, X'_s hX hno hst hs]; exact v_mono I x (Finset.empty_subset _)
  · rw [X'_o hX hno hst hs hx]

lemma no_res' (x y : Fin n) : ¬ Resents U (newX I.graph U.a U.b X s t) x y := by
  rintro ⟨hxy, hlt⟩
  exact hno x y ⟨hxy, lt_of_le_of_lt (improve hX hno hst hs x) hlt⟩

lemma orient' : IsOrientation I.graph (newX I.graph U.a U.b X s t) := by
  have hO := hX.1.1
  have D1 : ∀ y, y ≠ s → Disjoint ((newX I.graph U.a U.b X s t) s) ((newX I.graph U.a U.b X s t) y) := by
    intro y hys
    rw [X'_s hX hno hst hs, X'_o hX hno hst hs hys]
    by_cases hyt : y = t
    · subst hyt; exact B_disj_t hX hno hst hs
    · rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
      exact Finset.subset_empty.1 ((Finset.inter_subset_inter_left (B_sub hX hno hst hs)).trans
        (by rw [inter_empty_of_ne hO hys hyt]))
  refine ⟨?_, ?_⟩
  · intro x y hxy
    by_cases hxs : x = s
    · rw [hxs]; exact D1 y (fun h => hxy (hxs.trans h.symm))
    by_cases hys : y = s
    · rw [hys]; exact (D1 x hxs).symm
    rw [X'_o hX hno hst hs hxs, X'_o hX hno hst hs hys]; exact hO.1 hxy
  · intro x
    by_cases hxs : x = s
    · rw [hxs, X'_s hX hno hst hs]; exact (B_sub hX hno hst hs).trans (Eij_subset_E I.graph s t)
    · rw [X'_o hX hno hst hs hxs]; exact hO.2 x

lemma alloc_sub : allocated X ⊆ allocated (newX I.graph U.a U.b X s t) := by
  intro g hg
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg ⊢
  obtain ⟨x, hx⟩ := hg
  have hxs : x ≠ s := by intro h; rw [h, hs] at hx; simp at hx
  exact ⟨x, by rw [X'_o hX hno hst hs hxs]; exact hx⟩

lemma unitary' : IsUnitary U (newX I.graph U.a U.b X s t) := by
  intro x
  refine ⟨?_, ?_⟩
  · intro y hyx
    by_cases hxs : x = s
    · subst hxs
      unfold Holds
      rw [X'_s hX hno hst hs]
      by_cases hyt : y = t
      · subst hyt
        rw [Finset.inter_eq_left.2 (B_sub hX hno hst hs)]
        rcases B_form hX hno hst hs with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.1
          ((Eij_disj I.graph x (Ne.symm hyt)).mono_left (B_sub hX hno hst hs))))
    · unfold Holds; rw [X'_o hX hno hst hs hxs]; exact (hX.1.2.1 x).1 y hyx
  · intro C hC hCd
    have hCd' : Disjoint C (allocated X) := hCd.mono_right (alloc_sub hX hno hst hs)
    exact le_trans ((hX.1.2.1 x).2 C hC hCd') (improve hX hno hst hs x)

lemma heightOne' : IsHeightOne U (newX I.graph U.a U.b X s t) := by
  have hF := hX.1.2.2.1
  refine ⟨⟨orient' hX hno hst hs, unitary' hX hno hst hs, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine hF.1.anti ?_
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab
    exact absurd hab.2 (by rintro (h | h) <;> exact no_res' hX hno hst hs _ _ h)
  · intro u w h; exact absurd h (no_res' hX hno hst hs u w)
  · intro u w h; exact absurd h (no_res' hX hno hst hs u w)
  · intro u w z h; exact absurd h (no_res' hX hno hst hs u w)

lemma pre74 : IsHeightOne U (newX I.graph U.a U.b X s t) ∧ ∃ s' t' : Fin n, IsSupportPair U (newX I.graph U.a U.b X s t) s' t' ∧
    (∀ y, ¬ Resents U (newX I.graph U.a U.b X s t) s' y) ∧
    ∀ p q, Resents U (newX I.graph U.a U.b X s t) p q → p ≠ t' → I.v t' (Dset U (newX I.graph U.a U.b X s t) t' ∪ U.a t' p) ≤ I.v t' ((newX I.graph U.a U.b X s t) t') := by
  refine ⟨heightOne' hX hno hst hs, s, t, ⟨hst, ?_, ?_, ?_⟩, fun y => no_res' hX hno hst hs s y,
    fun p q h => absurd h (no_res' hX hno hst hs p q)⟩
  · rintro ⟨x, hx⟩; exact no_res' hX hno hst hs x s hx
  · rintro ⟨x, hx⟩; exact no_res' hX hno hst hs x t hx
  · rw [X'_s hX hno hst hs]; exact B_form hX hno hst hs

end

theorem poly_empty :
    PolyTimeEFXFrom4 fun n m I U X s t _ _ =>
      IsHeightOne U X ∧ (∀ x y, ¬ Resents U X x y) ∧ s ≠ t ∧ X s = ∅ := by
  obtain ⟨A, p, hA⟩ := lemma_7_4
  exact ⟨fun n m Γ a b X s t _ _ => A n m Γ a b (newX Γ a b X s t), p,
    fun n m I U X s t _ _ hI ⟨hX, hno, hst, hs⟩ =>
      hA n m I U (newX I.graph U.a U.b X s t) hI (pre74 hX hno hst hs)⟩

theorem poly_nonempty :
    PolyTimeEFXFrom fun n m I U X =>
      IsSimpleHeightOne U X ∧ (∀ x y, ¬ Resents U X x y) ∧ ∃ s, X s ≠ ∅ := by
  refine PolyTimeEFXFrom.mono lemma_7_4 ?_
  rintro n m I U X - ⟨hX, hno, s, hs⟩
  rcases hX.1.2 s with h | ⟨t, hts, ht⟩
  · exact absurd h hs
  refine ⟨hX.2, s, t, ⟨Ne.symm hts, ?_, ?_, ht.imp id id⟩, fun y => hno s y,
    fun p q h => absurd h (hno p q)⟩
  · rintro ⟨x, hx⟩; exact hno x s hx
  · rintro ⟨x, hx⟩; exact hno x t hx

theorem poly_small :
    PolyTimeEFXFrom fun n m I U X => n ≤ 1 := by
  refine ⟨fun n m _ _ _ _ => OracleProg.ret (fun _ => ∅), 0, fun n m I U X _ hn => ?_⟩
  have hm : ∀ g : Fin m, False := by
    intro g
    apply I.graph.loopless g
    induction I.graph.ends g using Sym2.ind with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff]
      exact Fin.ext (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, by simp⟩
  · intro i j _; simp
  · ext g; exact (hm g).elim
  · intro i j _ ⟨g, hg, _⟩; simp at hg

end EFXMultigraph.EANR

open EFXMultigraph in
theorem solution : PolyTimeEFXFrom fun n m I U X => InMainCaseD U X ∧ ∀ x y : Fin n, ¬ Resents U X x y := by
  refine PolyTimeEFXFrom.mono (EANR.poly_nonempty.or
    ((PolyTimeEFXFrom4.exists EANR.poly_empty).or EANR.poly_small)) ?_
  rintro n m I U X - ⟨hX, hno⟩
  by_cases hne : ∃ s, X s ≠ ∅
  · exact Or.inl ⟨hX.1, hno, hne⟩
  right
  push Not at hne
  by_cases hn : n ≤ 1
  · exact Or.inr hn
  left
  exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, hX.1.2, hno,
    by simp [Fin.ext_iff], hne _⟩
