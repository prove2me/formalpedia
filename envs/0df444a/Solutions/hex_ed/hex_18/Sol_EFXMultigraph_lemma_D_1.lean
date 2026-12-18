-- Prove2me | solution 1 for EFXMultigraph.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:51:30.579711+00:00
-- url     : https://prove2.me/submissions/15043010-f302-4b0e-ae28-fce2f3ca7221

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_a5.hex_11.Thm_EFXMultigraph_observation_3_2
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_8d.hex_97.Thm_EFXMultigraph_reduceTrees_poly
import Theorems.hex_90.hex_56.Thm_EFXMultigraph_lemma_4_3g
import Theorems.hex_3e.hex_fb.Thm_EFXMultigraph_reduceTrees_progress_43g
import Theorems.hex_99.hex_70.Thm_EFXMultigraph_lemma_4_6g
import Theorems.hex_01.hex_d7.Thm_EFXMultigraph_lemma_D_1_dump
import Theorems.hex_35.hex_81.Thm_EFXMultigraph_lemma_5_6
import Theorems.hex_b2.hex_72.Thm_EFXMultigraph_lemma_5_7
import Theorems.hex_06.hex_2f.Thm_EFXMultigraph_lemma_6_1
import Theorems.hex_95.hex_29.Thm_EFXMultigraph_lemma_7_3
import Theorems.hex_91.hex_fc.Thm_EFXMultigraph_lemma_7_5

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PKGD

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
  ·
    have h1 : U.a j i ⊆ X j := by rw [← h]; exact Finset.inter_subset_left
    exact le_trans (le_a_ij U j i).2.1 (I.mono _ _ _ h1)
  · have h1 : U.b i j ⊆ X j := by
      have : X j ∩ I.graph.Eij j i = U.b i j := h
      rw [← this]; exact Finset.inter_subset_left
    exact I.mono _ _ _ h1
  ·
    rcases (hU i).1 j (Ne.symm hij) with h' | h' | h'
    ·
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
    ·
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
    ·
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

end EFXMultigraph.PKGD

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

lemma a_eq_empty {x y z : Fin n} (hyz : y ≠ z) (h : U.a x y = U.a x z) : U.a x y = ∅ := by
  have h1 := a_sub U x y
  have h2 : U.a x y ⊆ I.graph.Eij x z := h ▸ a_sub U x z
  exact Finset.subset_empty.1 (fun g hg =>
    absurd (h2 hg) (Finset.disjoint_left.1 (Eij_disj hyz) (h1 hg)))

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

section U2

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

lemma disj_of_E {S T : Finset (Fin m)} {i j y : Fin n} (hS : S ⊆ I.graph.Eij i j)
    (hT : T ⊆ I.graph.E y) (hi : y ≠ i) (hj : y ≠ j) : Disjoint S T := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rcases mem_Eij_E (hS h1) (hT h2) with h | h
  · exact hi h
  · exact hj h

variable {X : Alloc n m} {s t p q : Fin n}

lemma pre_ne (hpre : U2Pre U X s t p q) :
    s ≠ t ∧ p ≠ q ∧ p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t :=
  ⟨hpre.2.1.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2.1⟩

lemma Y_t : u2Assign U X t p q t = U.a t p ∪ (Bset U t \ I.graph.Eij t p) := by
  simp [u2Assign]

lemma Y_p (h : p ≠ t) : u2Assign U X t p q p = U.a p q := by
  simp [u2Assign, h]

lemma Y_q (h1 : q ≠ t) (h2 : q ≠ p) : u2Assign U X t p q q = ∅ := by
  simp [u2Assign, h1, h2]

lemma Y_o {j : Fin n} (h1 : j ≠ t) (h2 : j ≠ p) (h3 : j ≠ q) :
    u2Assign U X t p q j = if X j ⊆ I.graph.Eij j t then U.a j t else X j := by
  simp [u2Assign, h1, h2, h3]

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

lemma Y_other (hpre : U2Pre U X s t p q) {j : Fin n} (h1 : j ≠ t) (h2 : j ≠ p) (h3 : j ≠ q) :
    (u2Assign U X t p q j = U.a j t ∧ I.v j (X j) ≤ I.v j (U.a j t)) ∨
      (u2Assign U X t p q j = X j ∧ Disjoint (X j) (I.graph.E t)) := by
  obtain ⟨k, hk, hX⟩ := hpre.2.2.2.2.2.2.2.1 j h1
  rw [Y_o U h1 h2 h3]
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
  · right; refine ⟨rfl, ?_⟩
    have hkt : k ≠ t := by rintro rfl; exact hs (single_sub U hX)
    exact Finset.disjoint_of_subset_left (single_sub U hX) (Eij_E_disj (Ne.symm h1) (Ne.symm hkt))

lemma Y_orient (hpre : U2Pre U X s t p q) : IsOrientation I.graph (u2Assign U X t p q) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  have hO := hpre.1.1.1
  have hYp := Y_p U (X := X) (q := q) hpt
  have hYq := Y_q U (X := X) (p := p) hqt (Ne.symm hpq)
  have hYt := Y_t U (X := X) (t := t) (p := p) (q := q)
  set Y := u2Assign U X t p q

  have cls : ∀ x, x = t ∨ x = p ∨ x = q ∨ (x ≠ t ∧ x ≠ p ∧ x ≠ q ∧ Y x = U.a x t) ∨
      (x ≠ t ∧ x ≠ p ∧ x ≠ q ∧ Y x = X x ∧ Disjoint (X x) (I.graph.E t)) := by
    intro x
    by_cases h1 : x = t; · exact Or.inl h1
    by_cases h2 : x = p; · exact Or.inr (Or.inl h2)
    by_cases h3 : x = q; · exact Or.inr (Or.inr (Or.inl h3))
    rcases Y_other U hpre h1 h2 h3 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h.1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h⟩)))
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
        rw [Eij_comm] at *; intro g hg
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

end U2

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section U2b

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t p q : Fin n}

lemma Y_s (hpre : U2Pre U X s t p q) : u2Assign U X t p q s = U.a s t := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  rw [Y_o U hst (Ne.symm hps) (Ne.symm hqs), if_pos]
  rcases hpre.2.1.2.2.2 with h | h <;> rw [h]
  · exact a_sub U s t
  · rw [Eij_comm]; exact b_sub U t s

lemma cand_bpq (hpre : U2Pre U X s t p q) :
    FreeCandidate U (u2Assign U X t p q) q (U.b p q) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  refine ⟨⟨p, hpq, Or.inr rfl⟩, ?_⟩
  rw [Finset.disjoint_left]; intro g hg hA
  rw [mem_allocated] at hA; obtain ⟨z, hz⟩ := hA
  rcases holder (Y_orient U hpre) (b_sub U p q hg) hz with rfl | rfl
  · rw [Y_p U hpt] at hz; exact Finset.disjoint_left.1 (U.disjoint z q) hz hg
  · rw [Y_q U hqt (Ne.symm hpq)] at hz; simp at hz

lemma choose_facts (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    (∃ k, k ≠ q ∧ (B = U.a q k ∨ B = U.b k q)) ∧ Disjoint B (allocated (u2Assign U X t p q)) ∧
      ∀ D, FreeCandidate U (u2Assign U X t p q) q D → I.v q D ≤ I.v q B := by
  obtain ⟨⟨⟨k, hk, h⟩, hd⟩, hmax⟩ := hB.1 ⟨_, cand_bpq U hpre⟩
  exact ⟨⟨k, hk, h⟩, hd, hmax⟩

lemma Xq_orient (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    IsOrientation I.graph (Function.update (u2Assign U X t p q) q B) := by
  obtain ⟨⟨k, hk, hBk⟩, hd, -⟩ := choose_facts U hpre hB
  have hO := Y_orient U hpre
  set Y := u2Assign U X t p q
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

lemma Xq_holds (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) (x : Fin n) :
    ∀ k, k ≠ x → Holds I.graph (Function.update (u2Assign U X t p q) q B) x k (U.a x k) ∨
      Holds I.graph (Function.update (u2Assign U X t p q) q B) x k (U.b k x) ∨
      Holds I.graph (Function.update (u2Assign U X t p q) q B) x k ∅ := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨⟨k0, hk0, hBk⟩, -, -⟩ := choose_facts U hpre hB
  by_cases hxq : x = q
  · subst hxq
    exact holds_single U hk0 (by rw [Function.update_self]; exact hBk)
  have hX : ∀ y, y ≠ q → Function.update (u2Assign U X t p q) q B y = u2Assign U X t p q y :=
    fun y hy => Function.update_of_ne hy _ _
  by_cases hxp : x = p
  · subst hxp
    exact holds_single U hpq.symm (by rw [hX _ hxq, Y_p U hpt]; exact Or.inl rfl)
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

lemma Xq_val (hpre : U2Pre U X s t p q) {x : Fin n} (hxq : x ≠ q) (hxp : x ≠ p) :
    I.v x (X x) ≤ I.v x (u2Assign U X t p q x) := by
  by_cases hxt : x = t
  · subst hxt; rw [Y_t]; exact le_of_lt hpre.2.2.2.2.2.2.2.2.2
  rcases Y_other U hpre hxt hxp hxq with h | h
  · rw [h.1]; exact h.2
  · rw [h.1]

lemma Xq_res (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    {x y : Fin n} (hxq : x ≠ q)
    (h : Resents U (Function.update (u2Assign U X t p q) q B) x y) :
    x ≠ p ∧ Resents U X x y ∧ y ≠ t ∧ y ≠ p ∧ y ≠ q ∧ y ≠ s ∧ X y = U.a y x ∧
      Function.update (u2Assign U X t p q) q B y = U.a y x := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨⟨hO, hUn, hF, h4⟩, hh⟩ := hpre.1
  obtain ⟨-, hsnr, htnr, -⟩ := hpre.2.1
  obtain ⟨hpnr, hqnone, hXq, hpbest⟩ := hpre.2.2.2.2.2.2.2.2.1
  rw [Resents, Function.update_of_ne hxq] at h
  have hxp : x ≠ p := by
    rintro rfl; rw [Y_p U hpt] at h; exact absurd (hpbest y) (not_le.2 h.2)
  have hXres : Resents U X x y := ⟨h.1, lt_of_le_of_lt (Xq_val U hpre hxq hxp) h.2⟩
  have hXy := h4 x y hXres
  have hyt : y ≠ t := by rintro rfl; exact htnr ⟨x, hXres⟩
  have hys : y ≠ s := by rintro rfl; exact hsnr ⟨x, hXres⟩
  have hyp : y ≠ p := by rintro rfl; exact hpnr ⟨x, hXres⟩
  have hyq : y ≠ q := by
    rintro rfl
    have he := a_eq_empty U hxp (hXy.symm.trans hXq)
    exact no_resent_empty U hO hUn hXy he hXres
  refine ⟨hxp, hXres, hyt, hyp, hyq, hys, hXy, ?_⟩
  rw [Function.update_of_ne hyq, Y_o U hyt hyp hyq]
  split_ifs with hs
  · by_cases hxt : x = t
    · subst hxt; rfl
    · exfalso
      have he : U.a y x = ∅ := Finset.subset_empty.1 (fun g hg =>
        absurd (hs (hXy ▸ hg)) (Finset.disjoint_left.1 (Eij_disj hxt) (a_sub U y x hg)))
      exact no_resent_empty U hO hUn hXy he hXres
  · exact hXy

lemma Xq_res_q (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) {y : Fin n}
    (h : Resents U (Function.update (u2Assign U X t p q) q B) q y) :
    y ≠ t ∧ y ≠ s ∧ y ≠ q ∧ Function.update (u2Assign U X t p q) q B y = U.a y q := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨-, -, hmax⟩ := choose_facts U hpre hB
  have hO := Y_orient U hpre
  set Y := u2Assign U X t p q with hYdef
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
  have hys : y ≠ s := by
    rintro rfl
    apply hnd; rw [hYdef, Y_s U hpre]
    exact Finset.disjoint_of_subset_left (a_sub U _ t)
      (Finset.disjoint_of_subset_right (by rw [Eij_comm]; exact a_sub U q _)
        (Eij_disj (Ne.symm hqt)))
  refine ⟨hyt, hys, hyq, ?_⟩
  rw [Function.update_of_ne hyq]

  have hsingle : ∃ k, k ≠ y ∧ (Y y = U.a y k ∨ Y y = U.b k y) := by
    by_cases hyp : y = p
    · subst hyp; exact ⟨q, hpq.symm, Or.inl (Y_p U hpt)⟩
    rcases Y_other U hpre hyt hyp hyq with h' | h'
    · exact ⟨t, Ne.symm hyt, Or.inl h'.1⟩
    · rw [hYdef, h'.1]; exact hpre.2.2.2.2.2.2.2.1 y hyt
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

end U2b

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section U2c

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t p q : Fin n}

lemma alloc_Y_sub (hpre : U2Pre U X s t p q) (B : Finset (Fin m)) :
    allocated (u2Assign U X t p q) ⊆ allocated (Function.update (u2Assign U X t p q) q B) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  intro g hg; rw [mem_allocated] at hg ⊢; obtain ⟨z, hz⟩ := hg
  by_cases hzq : z = q
  · subst hzq; rw [Y_q U hqt (Ne.symm hpq)] at hz; simp at hz
  · exact ⟨z, by rw [Function.update_of_ne hzq]; exact hz⟩

lemma Xq_unit2 (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) (x : Fin n) :
    ∀ C, U.IsUnit C → Disjoint C (allocated (Function.update (u2Assign U X t p q) q B)) →
      I.v x C ≤ I.v x (Function.update (u2Assign U X t p q) q B x) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨⟨hO, hUn, hF, h4⟩, hh⟩ := hpre.1
  obtain ⟨hpnr, hqnone, hXq, hpbest⟩ := hpre.2.2.2.2.2.2.2.2.1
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
    have hYq : u2Assign U X t p x x = ∅ := Y_q U hqt (Ne.symm hpq)

    have freeY : ∀ D, D ⊆ I.graph.Eij k x → Disjoint D (u2Assign U X t p x k ∩ I.graph.Eij k x) →
        Disjoint D (allocated (u2Assign U X t p x)) := by
      intro D hD hd
      rw [Finset.disjoint_left]; intro g hg hA
      rw [mem_allocated] at hA; obtain ⟨z, hz⟩ := hA
      rcases holder hOY (hD hg) hz with rfl | rfl
      · exact Finset.disjoint_left.1 hd hg (Finset.mem_inter.2 ⟨hz, hD hg⟩)
      · rw [hYq] at hz; simp at hz
    rcases hkh with h | h | h
    ·
      have hbfree : Disjoint (U.b k x) (allocated (u2Assign U X t p x)) :=
        freeY _ (b_sub U k x) (by rw [h]; exact (U.disjoint k x).symm)
      have hbv := hmax _ ⟨⟨k, hk, Or.inr rfl⟩, hbfree⟩
      rcases hshape with e | e | e | e
      · exact hmax C ⟨⟨k, hk, Or.inl e⟩, hfreeY⟩
      · rw [e]; exact ((U.balanced x k).2.trans (min_le_right _ _)).trans hbv
      · have : C = ∅ := Finset.subset_empty.1 (fun g hg => absurd
          (mem_allocated.2 ⟨k, (Finset.mem_inter.1 (h ▸ e ▸ hg :
            g ∈ u2Assign U X t p x k ∩ I.graph.Eij k x)).1⟩)
          (Finset.disjoint_left.1 hfreeY hg))
        rw [this]; exact v_empty_le _ _
      · exact hmax C ⟨⟨k, hk, Or.inr e⟩, hfreeY⟩
    · have hafree : Disjoint (U.a x k) (allocated (u2Assign U X t p x)) :=
        freeY _ (by rw [Eij_comm]; exact a_sub U x k) (by rw [h]; exact U.disjoint x k)
      exact (unit_le_a U hshape).trans (hmax _ ⟨⟨k, hk, Or.inl rfl⟩, hafree⟩)
    · have hafree : Disjoint (U.a x k) (allocated (u2Assign U X t p x)) :=
        freeY _ (by rw [Eij_comm]; exact a_sub U x k) (by rw [h]; exact Finset.disjoint_empty_right _)
      exact (unit_le_a U hshape).trans (hmax _ ⟨⟨k, hk, Or.inl rfl⟩, hafree⟩)
  by_cases hxp : x = p
  · subst hxp
    apply unitary2_of U; intro k hk; left
    rw [Function.update_of_ne hxq, Y_p U hpt]; exact hpbest k
  apply unitary2_of U; intro k hk
  by_cases hr : Resents U (Function.update (u2Assign U X t p q) q B) x k
  · right
    obtain ⟨-, hXres, hkt, hkp, hkq, hks, hXk, hX'k⟩ := Xq_res U hpre hxq hr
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
    · have h1 : X x ∩ I.graph.Eij x k ⊆ Function.update (u2Assign U X t p q) q B x := by
        rw [Function.update_of_ne hxq, Y_o U hxt hxp hxq]
        split_ifs with hs
        · intro g hg
          exact absurd (hs (Finset.mem_inter.1 hg).1)
            (Finset.disjoint_left.1 (Eij_disj hkt) (Finset.mem_inter.1 hg).2)
        · exact Finset.inter_subset_left
      have h2 : X k ∩ I.graph.Eij x k ⊆ Function.update (u2Assign U X t p q) q B k := by
        rw [hX'k, ← hXk]; exact Finset.inter_subset_left
      have hfX := free_transfer hO hCsub h1 h2 hfree
      have hunit : U.IsUnit C := by
        rcases hshape with e | e | e | e
        · exact ⟨x, k, Ne.symm hk, Or.inl e⟩
        · exact ⟨x, k, Ne.symm hk, Or.inr e⟩
        · exact ⟨k, x, hk, Or.inl e⟩
        · exact ⟨k, x, hk, Or.inr e⟩
      rw [Function.update_of_ne hxq]
      exact ((hUn x).2 C hunit hfX).trans (Xq_val U hpre hxq hxp)
  · left; exact not_lt.1 (fun hlt => hr ⟨Ne.symm hk, hlt⟩)

lemma Xq_basic (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    IsBasic U (Function.update (u2Assign U X t p q) q B) ∧
      ¬ IsResented U (Function.update (u2Assign U X t p q) q B) q ∧
      (∀ x y z, Resents U (Function.update (u2Assign U X t p q) q B) x y →
        Resents U (Function.update (u2Assign U X t p q) q B) y z → x = q ∨ y = q ∨ z = q) := by
  have hh := hpre.1.2
  set X' := Function.update (u2Assign U X t p q) q B with hX'
  have hO' : IsOrientation I.graph X' := Xq_orient U hpre hB
  have hU' : IsUnitary U X' := fun x => ⟨Xq_holds U hpre hB x, Xq_unit2 U hpre hB x⟩
  have res4 : ∀ x y, Resents U X' x y → X' y = U.a y x := by
    intro x y h
    by_cases hxq : x = q
    · subst hxq; exact (Xq_res_q U hpre hB h).2.2.2
    · exact (Xq_res U hpre hxq h).2.2.2.2.2.2.2
  have qnr : ¬ IsResented U X' q := by
    rintro ⟨x, h⟩
    exact (Xq_res U hpre (fun e => h.1 e) h).2.2.2.2.1 rfl
  have nopath : ∀ x y z, x ≠ q → Resents U X' x y → ¬ Resents U X' y z := by
    intro x y z hxq h1 h2
    obtain ⟨-, hX1, -, -, hyq, -⟩ := Xq_res U hpre hxq h1
    obtain ⟨-, hX2, -⟩ := Xq_res U hpre hyq h2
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

lemma Xq_not_res (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) {y : Fin n} (hy : y = s ∨ y = t) :
    ¬ IsResented U (Function.update (u2Assign U X t p q) q B) y := by
  rintro ⟨x, h⟩
  by_cases hxq : x = q
  · subst hxq
    obtain ⟨hyt, hys, -⟩ := Xq_res_q U hpre hB h
    rcases hy with rfl | rfl
    · exact hys rfl
    · exact hyt rfl
  · obtain ⟨-, -, hyt, -, -, hys, -⟩ := Xq_res U hpre hxq h
    rcases hy with rfl | rfl
    · exact hys rfl
    · exact hyt rfl

lemma Xq_h1 (hpre : U2Pre U X s t p q) (B : Finset (Fin m)) :
    ∀ r, r ∉ ({s, t, p} : Finset (Fin n)) → (({s, t, p} : Finset (Fin n)).erase p).Nonempty →
      ∃ i ∈ ({s, t, p} : Finset (Fin n)).erase p,
        (∀ l ∈ ({s, t, p} : Finset (Fin n)).erase p, I.v r (U.a r l) ≤ I.v r (U.a r i)) ∧
        (Disjoint (Function.update (u2Assign U X t p q) q B i) (U.a i r) ∨
          Disjoint (Function.update (u2Assign U X t p q) q B i) (U.a r i)) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  intro r hr _
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  obtain ⟨hrs, hrt, hrp⟩ := hr
  have hmem : ∀ l, l ∈ ({s, t, p} : Finset (Fin n)).erase p ↔ l = s ∨ l = t := by
    intro l
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hl, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hl
    · rintro (h | h)
      · exact ⟨by rw [h]; exact Ne.symm hps, Or.inl h⟩
      · exact ⟨by rw [h]; exact Ne.symm hpt, Or.inr (Or.inl h)⟩
  by_cases hv : I.v r (U.a r t) ≤ I.v r (U.a r s)
  · refine ⟨s, (hmem s).2 (Or.inl rfl), fun l hl => ?_, Or.inl ?_⟩
    · rcases (hmem l).1 hl with rfl | rfl
      · exact le_refl _
      · exact hv
    · rw [Function.update_of_ne (Ne.symm hqs), Y_s U hpre]
      exact Finset.disjoint_of_subset_left (a_sub U s t)
        (Finset.disjoint_of_subset_right (a_sub U s r) (Eij_disj (Ne.symm hrt)))
  · refine ⟨t, (hmem t).2 (Or.inr rfl), fun l hl => ?_, Or.inr ?_⟩
    · rcases (hmem l).1 hl with rfl | rfl
      · exact le_of_lt (not_le.1 hv)
      · exact le_refl _
    · rw [Function.update_of_ne (Ne.symm hqt), Y_t, Finset.disjoint_left]
      intro g hg hga
      have hgE : g ∈ I.graph.Eij t r := by rw [Eij_comm]; exact a_sub U r t hga
      have : g ∈ U.b r t := by
        rw [← Yt_inter U hrt hrp]; exact Finset.mem_inter.2 ⟨hg, hgE⟩
      exact Finset.disjoint_left.1 (U.disjoint r t) hga this

lemma Xq_h4 (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    ∀ x, x ∉ ({s, t, p} : Finset (Fin n)) →
      HoldsExactlyOneUnit U (Function.update (u2Assign U X t p q) q B) x := by
  obtain ⟨⟨k, hk, hBk⟩, -, -⟩ := choose_facts U hpre hB
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨-, hxt, hxp⟩ := hx
  by_cases hxq : x = q
  · subst hxq; exact ⟨k, hk, by rw [Function.update_self]; exact hBk⟩
  unfold HoldsExactlyOneUnit
  rw [Function.update_of_ne hxq]
  rcases Y_other U hpre hxt hxp hxq with h | h
  · exact ⟨t, Ne.symm hxt, Or.inl h.1⟩
  · rw [h.1]; exact hpre.2.2.2.2.2.2.2.1 x hxt

lemma Xq_p (hpre : U2Pre U X s t p q) (B : Finset (Fin m)) :
    Function.update (u2Assign U X t p q) q B p = U.a p q ∧
      ∀ y, ¬ Resents U (Function.update (u2Assign U X t p q) q B) p y := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  have hXp : Function.update (u2Assign U X t p q) q B p = U.a p q := by
    rw [Function.update_of_ne hpq, Y_p U hpt]
  refine ⟨hXp, fun y h => ?_⟩
  rw [Resents, hXp] at h
  exact absurd (hpre.2.2.2.2.2.2.2.2.1.2.2.2 y) (not_le.2 h.2)

end U2c

end EFXMultigraph.S7

namespace EFXMultigraph.S7

open EFXMultigraph

section U2d

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)
variable {X : Alloc n m} {s t p q : Fin n}

lemma u2_full (hI : I.Cancelable) (hpre : U2Pre U X s t p q) {B : Finset (Fin m)}
    (hB : IsChoose U (u2Assign U X t p q) q B) :
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (u2Assign U X t p q) q B) q len Xs roots →
      len ≤ n) ∧
    (∀ len Xs roots, ReduceTreesPrefix U (Function.update (u2Assign U X t p q) q B) q len Xs roots →
      TreeHeightGtOne U (Xs len) (roots len) →
        ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) ∧
    ∀ X'' len, ReduceTreesRun U (Function.update (u2Assign U X t p q) q B) q X'' len →
      IsHeightOne U X'' ∧ IsSupportPair U X'' s t ∧ (∀ x, x ≠ t → HoldsExactlyOneUnit U X'' x) ∧
      (∀ x y, (x = t ∨ x = s) → Resents U X'' x y → Resents U X x y) ∧
      X'' t = U.a t p ∪ (Bset U t \ I.graph.Eij t p) := by
  obtain ⟨hst, hpq, hps, hpt, hqs, hqt⟩ := pre_ne U hpre
  obtain ⟨hbasic, hqnr, hpath⟩ := Xq_basic U hpre hB
  set X' := Function.update (u2Assign U X t p q) q B with hX'
  have hh0 : q ∉ ({s, t, p} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hqs, hqt, Ne.symm hpq⟩
  have hpH : p ∈ ({s, t, p} : Finset (Fin n)) := by simp
  have hsH : s ∈ ({s, t, p} : Finset (Fin n)) := by simp
  have htH : t ∈ ({s, t, p} : Finset (Fin n)) := by simp
  have hXp := Xq_p U hpre B
  have h43 := lemma_4_3g I hI U X' hbasic {s, t, p} q hh0 p hpH (Xq_h1 U hpre B)
    ⟨Or.inl hXp.1, hXp.2⟩ hqnr (Xq_h4 U hpre hB)
  refine ⟨h43.2.1, fun len Xs roots hp hH => reduceTrees_progress_43g I hI U X' hbasic {s, t, p}
    q hh0 p hpH (Xq_h1 U hpre B) ⟨Or.inl hXp.1, hXp.2⟩ hqnr (Xq_h4 U hpre hB) len Xs roots hp hH,
    fun X'' len hrun => ?_⟩
  have h43' := h43.2.2 X'' len hrun
  obtain ⟨hH1, hfix, hnr, -, -⟩ := lemma_4_6g I hI U X' hbasic {s, t, p} q hh0 p hpH
    (Xq_h1 U hpre B) hXp ⟨hqnr, hpath⟩ (Xq_h4 U hpre hB) X'' len hrun
  have hXs : X' s = U.a s t := by rw [hX', Function.update_of_ne (Ne.symm hqs), Y_s U hpre]
  have hXs'' : X'' s = U.a s t := (hfix s hsH).trans hXs
  have hXp'' : X'' p = U.a p q := (hfix p hpH).trans hXp.1
  refine ⟨hH1, ⟨hst, hnr s hsH (Ne.symm hps) (Xq_not_res U hpre hB (Or.inl rfl)),
    hnr t htH (Ne.symm hpt) (Xq_not_res U hpre hB (Or.inr rfl)), Or.inl hXs''⟩,
    fun x hxt => ?_, fun x y hx h => ?_, ?_⟩
  · by_cases hxs : x = s
    · subst hxs; exact ⟨t, hst.symm, Or.inl hXs''⟩
    by_cases hxp : x = p
    · subst hxp; exact ⟨q, hpq.symm, Or.inl hXp''⟩
    refine h43'.2.1 x ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hxs, hxt, hxp⟩
  · have hxH : x ∈ ({s, t, p} : Finset (Fin n)) := by
      rcases hx with rfl | rfl <;> simp
    have hxq : x ≠ q := fun e => hh0 (e ▸ hxH)
    have h' : Resents U X' x y := by
      unfold Resents at h ⊢; rw [hfix x hxH] at h; exact h
    exact (Xq_res U hpre hxq h').2.1
  · rw [hfix t htH, hX', Function.update_of_ne (Ne.symm hqt), Y_t]

end U2d

end EFXMultigraph.S7

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ}

noncomputable def AsetR (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (i : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ X j ∩ Γ.Eij i j = ∅).biUnion
      (fun j => a i j) ∪
    (Finset.univ.filter fun j =>
        j ≠ i ∧ X i ∩ Γ.Eij i j = ∅ ∧ (X j ∩ Γ.Eij i j).Nonempty).biUnion
      (fun j => Γ.Eij i j \ X j)

lemma AsetR_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i : Fin n) :
    AsetR I.graph U.a X i = Aset U X i := rfl

noncomputable def updateU1R (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (i j : Fin n) : Alloc n m :=
  Function.update (Function.update X j (b i j ∪ AsetR Γ a X j)) i (a i j)

lemma updateU1R_eq {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i j : Fin n) :
    updateU1R I.graph U.a U.b X i j = updateU1 U X i j := rfl

noncomputable def padR (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) : Alloc n m :=
  fun y => if h : X y = ∅ ∧ ¬ (∃ j, j ≠ y ∧ (X y = a y j ∨ X y = b j y)) ∧
      ∃ j, j ≠ y ∧ X j ≠ ∅ ∧ X j ∩ Γ.Eij y j = ∅ then a y (Classical.choose h.2.2) else X y

section Pad

variable {I : MultigraphInstance n m} {U : UnitBundles I}

lemma padR_cases (X : Alloc n m) (y : Fin n) :
    padR I.graph U.a U.b X y = X y ∨
      (X y = ∅ ∧ ¬ HoldsExactlyOneUnit U X y ∧ ∃ j, j ≠ y ∧ X j ≠ ∅ ∧
        X j ∩ I.graph.Eij y j = ∅ ∧ padR I.graph U.a U.b X y = U.a y j) := by
  unfold padR
  split_ifs with h
  · right
    obtain ⟨hj1, hj2, hj3⟩ := Classical.choose_spec h.2.2
    exact ⟨h.1, h.2.1, _, hj1, hj2, hj3, rfl⟩
  · left; rfl

lemma padR_of_heo (X : Alloc n m) (y : Fin n) (h : HoldsExactlyOneUnit U X y) :
    padR I.graph U.a U.b X y = X y := by
  rcases padR_cases (U := U) X y with e | ⟨-, hn, -⟩
  · exact e
  · exact absurd h hn

lemma padR_of_ne (X : Alloc n m) (y : Fin n) (h : X y ≠ ∅) :
    padR I.graph U.a U.b X y = X y := by
  rcases padR_cases (U := U) X y with e | ⟨he, -⟩
  · exact e
  · exact absurd he h

lemma padR_heo (X : Alloc n m) (y : Fin n) (hy : X y = ∅)
    (hj : ∃ j, j ≠ y ∧ X j ≠ ∅ ∧ X j ∩ I.graph.Eij y j = ∅) :
    HoldsExactlyOneUnit U (padR I.graph U.a U.b X) y := by
  by_cases hh : HoldsExactlyOneUnit U X y
  · rw [HoldsExactlyOneUnit, padR_of_heo X y hh]; exact hh
  · have h : X y = ∅ ∧ ¬ (∃ j, j ≠ y ∧ (X y = U.a y j ∨ X y = U.b j y)) ∧
        ∃ j, j ≠ y ∧ X j ≠ ∅ ∧ X j ∩ I.graph.Eij y j = ∅ := ⟨hy, hh, hj⟩
    refine ⟨Classical.choose h.2.2, (Classical.choose_spec h.2.2).1, Or.inl ?_⟩
    unfold padR; rw [dif_pos h]

lemma padR_sub (X : Alloc n m) (y : Fin n) : X y ⊆ padR I.graph U.a U.b X y := by
  rcases padR_cases (U := U) X y with e | ⟨he, -⟩
  · rw [e]
  · rw [he]; exact Finset.empty_subset _

lemma padR_free {X : Alloc n m} (hO : IsOrientation I.graph X) {y j : Fin n} (hjy : j ≠ y)
    (hy : X y = ∅) (hXj : X j ∩ I.graph.Eij y j = ∅) : Disjoint (U.a y j) (allocated X) := by
  apply unalloc_of hO (a_sub U y j)
  · rw [hy]; exact Finset.disjoint_empty_right _
  · rw [Finset.disjoint_left]; intro g hg hgX
    have : g ∈ X j ∩ I.graph.Eij y j := Finset.mem_inter.2 ⟨hgX, a_sub U y j hg⟩
    rw [hXj] at this; simp at this

lemma padR_val (X : Alloc n m) (hB : IsBasic U X) (y : Fin n) :
    I.v y (padR I.graph U.a U.b X y) = I.v y (X y) := by
  rcases padR_cases (U := U) X y with e | ⟨he, -, j, hjy, -, hXj, e⟩
  · rw [e]
  · rw [e]
    apply le_antisymm
    · exact (hB.2.1 y).2 _ (isUnit_a (Ne.symm hjy)) (padR_free hB.1 hjy he hXj)
    · rw [he]; exact I.mono _ _ _ (Finset.empty_subset _)

lemma padR_resents (X : Alloc n m) (hB : IsBasic U X) :
    Resents U (padR I.graph U.a U.b X) = Resents U X := by
  funext y z
  simp only [Resents, padR_val X hB y]

lemma padR_alloc_sub (X : Alloc n m) : allocated X ⊆ allocated (padR I.graph U.a U.b X) := by
  intro g hg
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg ⊢
  obtain ⟨y, hy⟩ := hg
  exact ⟨y, padR_sub (U := U) X y hy⟩

lemma padR_heightOne (X : Alloc n m) (hH : IsHeightOne U X) :
    IsHeightOne U (padR I.graph U.a U.b X) := by
  have hB := hH.1
  have hO := hB.1
  set Y := padR I.graph U.a U.b X with hY
  have hR : Resents U Y = Resents U X := padR_resents X hB

  have hdisj : IsAllocation Y := by
    intro y z hyz
    rcases padR_cases (U := U) X y with ey | ⟨hey, -, j, hjy, hj0, hXj, ey⟩ <;>
    rcases padR_cases (U := U) X z with ez | ⟨hez, -, k, hkz, hk0, hXk, ez⟩
    · show Disjoint (Y y) (Y z); rw [hY, ey, ez]; exact hO.1 hyz
    · show Disjoint (Y y) (Y z); rw [hY, ey, ez]
      exact (disj_alloc_iff.1 (padR_free hO hkz hez hXk) y).symm
    · show Disjoint (Y y) (Y z); rw [hY, ey, ez]
      exact disj_alloc_iff.1 (padR_free hO hjy hey hXj) z
    · show Disjoint (Y y) (Y z); rw [hY, ey, ez]
      rw [Finset.disjoint_left]; intro g h1 h2
      have e := Eij_inter_eq I.graph (a_sub U y j h1) (a_sub U z k h2)
      rcases Sym2.eq_iff.1 e with ⟨h, -⟩ | ⟨h, h'⟩
      · exact hyz h
      · exact hk0 (by rw [← h]; exact hey)
  have hsubE : ∀ y, Y y ⊆ I.graph.E y := by
    intro y
    rcases padR_cases (U := U) X y with ey | ⟨-, -, j, -, -, -, ey⟩
    · rw [hY, ey]; exact hO.2 y
    · rw [hY, ey]; exact (a_sub U y j).trans (Eij_subset_E I.graph y j)
  have hun : ∀ y, UnitaryFor U Y y := by
    intro y
    refine ⟨?_, ?_⟩
    · intro j hjy
      rcases padR_cases (U := U) X y with ey | ⟨-, -, k, hky, -, -, ey⟩
      · show Holds I.graph Y y j (U.a y j) ∨ Holds I.graph Y y j (U.b j y) ∨ Holds I.graph Y y j ∅
        unfold Holds; rw [hY, ey]; exact (hB.2.1 y).1 j hjy
      · show Holds I.graph Y y j (U.a y j) ∨ Holds I.graph Y y j (U.b j y) ∨ Holds I.graph Y y j ∅
        unfold Holds; rw [hY, ey]
        by_cases hjk : j = k
        · subst hjk; left; exact Finset.inter_eq_left.2 (a_sub U y j)
        · right; right
          exact Finset.disjoint_iff_inter_eq_empty.1
            (Finset.disjoint_of_subset_left (a_sub U y k) (Eij_disj I.graph y (Ne.symm hjk)))
    · intro B hBu hBd
      have hBd' : Disjoint B (allocated X) :=
        Finset.disjoint_of_subset_right (padR_alloc_sub (U := U) X) hBd
      rw [padR_val X hB y]
      exact (hB.2.1 y).2 B hBu hBd'
  refine ⟨⟨⟨hdisj, hsubE⟩, hun, ?_, ?_⟩, ?_⟩
  · unfold ResentForest; rw [hR]; exact hB.2.2.1
  · intro i j hij
    rw [hR] at hij
    have e := hB.2.2.2 i j hij
    have hheo : HoldsExactlyOneUnit U X j := ⟨i, hij.1, Or.inl e⟩
    show Y j = U.a j i
    rw [hY, padR_of_heo X j hheo, e]
  · intro u w z h1 h2
    rw [hR] at h1 h2
    exact hH.2 u w z h1 h2

end Pad

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD.U1W

open EFXMultigraph EFXMultigraph.PKGD

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

lemma upd_i (X : Alloc n m) (i j : Fin n) : updateU1 U X i j i = U.a i j := by
  unfold updateU1; rw [Function.update_self]

lemma upd_j (X : Alloc n m) {i j : Fin n} (h : i ≠ j) :
    updateU1 U X i j j = U.b i j ∪ Aset U X j := by
  unfold updateU1; rw [Function.update_of_ne (Ne.symm h), Function.update_self]

lemma upd_o (X : Alloc n m) {i j x : Fin n} (hi : x ≠ i) (hj : x ≠ j) :
    updateU1 U X i j x = X x := by
  unfold updateU1; rw [Function.update_of_ne hi, Function.update_of_ne hj]

lemma unit_le_a {B : Finset (Fin m)} (hB : U.IsUnit B) {i l : Fin n}
    (hsub : B ⊆ I.graph.Eij i l) : I.v i B ≤ I.v i (U.a i l) := by
  rcases B.eq_empty_or_nonempty with he | ⟨g, hg⟩
  · rw [he]; exact v_mono I i (Finset.empty_subset _)
  obtain ⟨p, q, hpq, hBf⟩ := hB
  have hg1 : g ∈ I.graph.Eij p q := by
    rcases hBf with rfl | rfl
    · exact a_sub U p q hg
    · exact b_sub U p q hg
  have e := Eij_inter_eq I.graph hg1 (hsub hg)
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hBf with rfl | rfl
    · exact le_refl _
    · exact U.a_ge_b p q
  · rcases hBf with rfl | rfl
    · exact (le_a_ij U q p).1
    · exact (le_a_ij U q p).2.1

def U1App (U : UnitBundles I) (X : Alloc n m) (i j : Fin n) : Prop :=
  IsHeightOne U X ∧ Resents U X i j ∧ X j = U.a j i ∧ I.v j (X j) < I.v j (U.b i j ∪ Aset U X j)

section

variable {X : Alloc n m} {i j : Fin n} (hA : U1App U X i j)
include hA

lemma hij : i ≠ j := hA.2.1.1

lemma Xj_inter : X j ∩ I.graph.Eij j i = U.a j i := by
  rw [hA.2.2.1]; exact Finset.inter_eq_left.2 (a_sub U j i)

lemma aset_disj : Disjoint (Aset U X j) (I.graph.Eij j i) := by
  have hne : (X j ∩ I.graph.Eij j i).Nonempty := by
    rw [Xj_inter hA]; exact resent_nonempty hA.1.1 hA.2.1
  exact Finset.disjoint_iff_inter_eq_empty.2 (Aset_inter_of_q U hne)

lemma improve_i : I.v i (X i) < I.v i (updateU1 U X i j i) := by
  rw [upd_i]; exact hA.2.1.2

lemma improve_j (hI : I.Cancelable) : I.v j (X j) < I.v j (updateU1 U X i j j) := by
  rw [upd_j X (hij hA)]; exact hA.2.2.2

lemma improve_all (hI : I.Cancelable) (x : Fin n) :
    I.v x (X x) ≤ I.v x (updateU1 U X i j x) := by
  by_cases hxi : x = i
  · rw [hxi]; exact (improve_i hA).le
  by_cases hxj : x = j
  · rw [hxj]; exact (improve_j hA hI).le
  rw [upd_o X hxi hxj]

lemma resents_sub (hI : I.Cancelable) {x y : Fin n} (h : Resents U (updateU1 U X i j) x y) :
    Resents U X x y :=
  ⟨h.1, lt_of_le_of_lt (improve_all hA hI x) h.2⟩

lemma not_res_ij : ¬ Resents U (updateU1 U X i j) i j := by
  rintro ⟨-, hlt⟩; rw [upd_i] at hlt; exact lt_irrefl _ hlt

lemma i_not_res_X : ¬ IsResented U X i := by
  rintro ⟨x, hx⟩; exact hA.1.2 x i j hx hA.2.1

lemma not_res_i (hI : I.Cancelable) : ¬ IsResented U (updateU1 U X i j) i := by
  rintro ⟨x, hx⟩; exact i_not_res_X hA ⟨x, resents_sub hA hI hx⟩

lemma not_res_j (hI : I.Cancelable) : ¬ IsResented U (updateU1 U X i j) j := by
  rintro ⟨x, hx⟩
  have hxi := resent_unique hA.1.1 (resents_sub hA hI hx) hA.2.1
  rw [hxi] at hx; exact not_res_ij hA hx

lemma Eij_cov : I.graph.Eij i j ⊆ updateU1 U X i j i ∪ updateU1 U X i j j := by
  rw [upd_i, upd_j X (hij hA), ← U.cover i j]
  exact Finset.union_subset_union (subset_refl _) Finset.subset_union_left

lemma orient : IsOrientation I.graph (updateU1 U X i j) := by
  have hO := hA.1.1.1
  have hij' := hij hA
  have D1 : ∀ y, y ≠ i → Disjoint (updateU1 U X i j i) (updateU1 U X i j y) := by
    intro y hyi
    rw [upd_i]
    by_cases hyj : y = j
    · rw [hyj, upd_j X hij', Finset.disjoint_union_right]
      refine ⟨U.disjoint i j, ?_⟩
      exact ((aset_disj hA).mono_right (by rw [Eij_comm]; exact a_sub U i j)).symm
    · rw [upd_o X hyi hyj]
      exact Finset.disjoint_iff_inter_eq_empty.2 (by
        rw [Finset.inter_comm]
        exact Finset.subset_empty.1 ((Finset.inter_subset_inter_left (a_sub U i j)).trans
          (by rw [inter_empty_of_ne hO hyi hyj])))
  have D2 : ∀ y, y ≠ i → y ≠ j → Disjoint (updateU1 U X i j j) (updateU1 U X i j y) := by
    intro y hyi hyj
    rw [upd_j X hij', upd_o X hyi hyj, Finset.disjoint_union_left]
    refine ⟨?_, (disj_alloc_iff.1 (Aset_unalloc U hO j)) y⟩
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
    exact Finset.subset_empty.1 ((Finset.inter_subset_inter_left (b_sub U i j)).trans
      (by rw [inter_empty_of_ne hO hyi hyj]))
  refine ⟨?_, ?_⟩
  · intro x y hxy
    by_cases hxi : x = i
    · rw [hxi]; exact D1 y (fun h => hxy (hxi.trans h.symm))
    by_cases hyi : y = i
    · rw [hyi]; exact (D1 x hxi).symm
    by_cases hxj : x = j
    · rw [hxj]; exact D2 y hyi (fun h => hxy (hxj.trans h.symm))
    by_cases hyj : y = j
    · rw [hyj]; exact (D2 x hxi hxj).symm
    rw [upd_o X hxi hxj, upd_o X hyi hyj]; exact hO.1 hxy
  · intro x
    by_cases hxi : x = i
    · rw [hxi, upd_i]; exact (a_sub U i j).trans (Eij_subset_E I.graph i j)
    by_cases hxj : x = j
    · rw [hxj, upd_j X hij']
      exact Finset.union_subset ((b_sub U i j).trans (Eij_subset_E' I.graph i j))
        (Aset_subset_E U X j)
    rw [upd_o X hxi hxj]; exact hO.2 x

lemma unitary1 (x : Fin n) : ∀ y, y ≠ x →
    Holds I.graph (updateU1 U X i j) x y (U.a x y) ∨
      Holds I.graph (updateU1 U X i j) x y (U.b y x) ∨
      Holds I.graph (updateU1 U X i j) x y ∅ := by
  have hO := hA.1.1.1
  have hU := hA.1.1.2.1
  have hij' := hij hA
  intro y hyx
  unfold Holds
  by_cases hxi : x = i
  · subst hxi
    rw [upd_i]
    by_cases hyj : y = j
    · subst hyj; exact Or.inl (Finset.inter_eq_left.2 (a_sub U x y))
    · exact Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.1
        ((Eij_disj I.graph x (Ne.symm hyj)).mono_left (a_sub U x j))))
  by_cases hxj : x = j
  · subst hxj
    rw [upd_j X hij', Finset.union_inter_distrib_right]
    by_cases hyi : y = i
    · subst hyi
      refine Or.inr (Or.inl ?_)
      rw [Finset.disjoint_iff_inter_eq_empty.1 (aset_disj hA), Finset.union_empty]
      exact Finset.inter_eq_left.2 (by rw [Eij_comm]; exact b_sub U y x)
    have hb : U.b i x ∩ I.graph.Eij x y = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1
        ((Eij_disj I.graph x (Ne.symm hyi)).mono_left (by rw [Eij_comm]; exact b_sub U i x))
    rw [hb, Finset.empty_union]
    have hq : X x ∩ I.graph.Eij x y = ∅ := by
      rw [hA.2.2.1]
      exact Finset.disjoint_iff_inter_eq_empty.1
        ((Eij_disj I.graph x (Ne.symm hyi)).mono_left (a_sub U x i))
    by_cases hne : (X y ∩ I.graph.Eij x y).Nonempty
    · rw [Aset_inter_nonempty U hyx hq hne]
      rcases (hU y).1 x (Ne.symm hyx) with h | h | h <;> dsimp only [Holds] at h
      · refine Or.inr (Or.inl ?_)
        rw [Eij_comm I.graph x y]
        rw [← Finset.sdiff_inter_self_right, h, E_sdiff_a]
      · refine Or.inl ?_
        rw [Eij_comm I.graph x y, ← Finset.sdiff_inter_self_right, h, ← Eij_comm I.graph x y,
          E_sdiff_b]
      · exfalso; rw [Eij_comm I.graph x y, h] at hne; simp at hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact Or.inl (Aset_inter_empty U hyx hq hne)
  · rw [upd_o X hxi hxj]; exact (hU x).1 y hyx

lemma unitary2 (hI : I.Cancelable) (x : Fin n) (B : Finset (Fin m)) (hBu : U.IsUnit B)
    (hBd : Disjoint B (allocated (updateU1 U X i j))) : I.v x B ≤ I.v x (updateU1 U X i j x) := by
  have hO := hA.1.1.1
  have hU := hA.1.1.2.1
  have hres := hA.1.1.2.2.2
  have hij' := hij hA
  by_cases hBX : Disjoint B (allocated X)
  · exact le_trans ((hU x).2 B hBu hBX) (improve_all hA hI x)
  rw [Finset.not_disjoint_iff] at hBX
  obtain ⟨g, hgB, hgX⟩ := hBX
  have hgX' : ∀ y, g ∉ updateU1 U X i j y := fun y hy =>
    Finset.disjoint_left.1 (disj_alloc_iff.1 hBd y) hgB hy
  have hgE : g ∉ I.graph.Eij i j := by
    intro h
    rcases Finset.mem_union.1 (Eij_cov hA h) with h' | h'
    · exact hgX' i h'
    · exact hgX' j h'
  obtain ⟨y, -, hgy⟩ := Finset.mem_biUnion.1 hgX
  have hyi : y = i := by
    by_contra hyi
    by_cases hyj : y = j
    · rw [hyj, hA.2.2.1] at hgy
      exact hgE (by rw [Eij_comm]; exact a_sub U j i hgy)
    · exact hgX' y (by rw [upd_o X hyi hyj]; exact hgy)
  rw [hyi] at hgy

  obtain ⟨p, q, hpq, hBf⟩ := hBu
  have hgpq : g ∈ I.graph.Eij p q := by
    rcases hBf with rfl | rfl
    · exact a_sub U p q hgB
    · exact b_sub U p q hgB
  have hiE : i ∈ I.graph.ends g := (mem_E I.graph i g).1 (hO.2 i hgy)
  obtain ⟨l, hl⟩ := Sym2.mem_iff_exists.1 hiE
  have hgil : g ∈ I.graph.Eij i l := (mem_Eij I.graph i l g).2 hl
  have hEe : I.graph.Eij p q = I.graph.Eij i l := by
    ext g'; rw [mem_Eij, mem_Eij, Eij_inter_eq I.graph hgpq hgil]
  have hBsub : B ⊆ I.graph.Eij i l := by
    rw [← hEe]; rcases hBf with rfl | rfl
    · exact a_sub U p q
    · exact b_sub U p q
  have hBu : U.IsUnit B := ⟨p, q, hpq, hBf⟩
  have hli : l ≠ i := by
    intro h; rw [h, Eij_self] at hgil; simp at hgil
  have hlj : l ≠ j := by
    intro h; rw [h] at hgil; exact hgE hgil
  by_cases hxi : x = i
  · rw [hxi]
    refine le_trans ?_ (improve_i hA).le
    by_cases hil : Resents U X i l
    · have hXl := hres i l hil
      have hBb : B ⊆ U.b l i := by
        intro g' hg'
        have h1 : g' ∈ I.graph.Eij l i := by rw [Eij_comm]; exact hBsub hg'
        have h2 : g' ∉ U.a l i := by
          intro h
          have : g' ∈ updateU1 U X i j l := by rw [upd_o X hli hlj, hXl]; exact h
          exact Finset.disjoint_left.1 (disj_alloc_iff.1 hBd l) hg' this
        rw [← E_sdiff_a]; exact Finset.mem_sdiff.2 ⟨h1, h2⟩
      rcases (hU i).1 l hli with h | h | h <;> dsimp only [Holds] at h
      · exfalso
        have : I.v i (U.a i l) ≤ I.v i (X i) := by
          rw [← h]; exact v_mono I i Finset.inter_subset_left
        linarith [hil.2]
      · exact v_mono I i (hBb.trans (by rw [← h]; exact Finset.inter_subset_left))
      · exfalso
        have : g ∈ X i ∩ I.graph.Eij i l := Finset.mem_inter.2 ⟨hgy, hgil⟩
        rw [h] at this; simp at this
    · have : I.v i (U.a i l) ≤ I.v i (X i) := by
        by_contra hc; exact hil ⟨Ne.symm hli, lt_of_not_ge hc⟩
      exact le_trans (unit_le_a hBu hBsub) this
  by_cases hxl : x = l
  · rw [hxl]
    refine le_trans ?_ (improve_all hA hI l)
    have h1 : I.v l B ≤ I.v l (U.a l i) :=
      unit_le_a hBu (by rw [Eij_comm]; exact hBsub)
    have h2 : I.v l (U.a l i) ≤ I.v l (X l) := by
      by_contra hc; exact i_not_res_X hA ⟨l, hli, lt_of_not_ge hc⟩
    exact le_trans h1 h2
  · have : I.v x B = I.v x ∅ := by
      rw [I.supported, Finset.disjoint_iff_inter_eq_empty.1
        ((E_disj_Eij I.graph hxi hxl).mono_right hBsub).symm]
    rw [this]; exact v_mono I x (Finset.empty_subset _)

lemma heightOne (hI : I.Cancelable) : IsHeightOne U (updateU1 U X i j) := by
  have hF := hA.1.1.2.2.1
  have hres := hA.1.1.2.2.2
  have hh := hA.1.2
  refine ⟨⟨orient hA, fun x => ⟨unitary1 hA x, unitary2 hA hI x⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine hF.1.anti ?_
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab ⊢
    exact ⟨hab.1, hab.2.imp (resents_sub hA hI) (resents_sub hA hI)⟩
  · intro u w h1 h2; exact hF.2 u w (resents_sub hA hI h1) (resents_sub hA hI h2)
  · intro x y h
    have h0 := resents_sub hA hI h
    have hyi : y ≠ i := by
      intro e; rw [e] at h0; exact hh x i j h0 hA.2.1
    have hyj : y ≠ j := by
      intro e; rw [e] at h0 h
      have := resent_unique hA.1.1 h0 hA.2.1
      rw [this] at h; exact not_res_ij hA h
    rw [upd_o X hyi hyj]; exact hres x y h0
  · intro u w z h1 h2; exact hh u w z (resents_sub hA hI h1) (resents_sub hA hI h2)

end
end EFXMultigraph.PKGD.U1W

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ}

lemma a_self {I : MultigraphInstance n m} (U : UnitBundles I) (i : Fin n) : U.a i i = ∅ := by
  have := a_sub U i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this

lemma unit_le {I : MultigraphInstance n m} (U : UnitBundles I) (t : Fin n) (c : ℝ)
    (hfav : ∀ y, y ≠ t → I.v t (U.a t y) ≤ c) (h0 : I.v t ∅ ≤ c) (B : Finset (Fin m))
    (hB : U.IsUnit B) : I.v t B ≤ c := by
  obtain ⟨i, j, hij, hB⟩ := hB
  by_cases hi : i = t
  · subst hi
    rcases hB with rfl | rfl
    · exact hfav j (Ne.symm hij)
    · exact le_trans (U.a_ge_b i j) (hfav j (Ne.symm hij))
  by_cases hj : j = t
  · subst hj
    have h := le_a_ij U j i
    rcases hB with rfl | rfl
    · exact le_trans h.1 (hfav i hi)
    · exact le_trans h.2.1 (hfav i hi)
  · have hsub : B ⊆ I.graph.Eij i j := by
      rcases hB with rfl | rfl
      · exact a_sub U i j
      · exact b_sub U i j
    have he : B ∩ I.graph.E t = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hsub (E_disj_Eij I.graph (Ne.symm hi) (Ne.symm hj)).symm)
    rw [I.supported t B, he]; exact h0

lemma isResented_congr {I : MultigraphInstance n m} {U : UnitBundles I} {X Y : Alloc n m}
    (h : Resents U Y = Resents U X) (w : Fin n) : IsResented U Y w ↔ IsResented U X w := by
  unfold IsResented; rw [h]

lemma heo_congr {I : MultigraphInstance n m} {U : UnitBundles I} {X Y : Alloc n m} {x : Fin n}
    (h : Y x = X x) : HoldsExactlyOneUnit U Y x ↔ HoldsExactlyOneUnit U X x := by
  unfold HoldsExactlyOneUnit; rw [h]

lemma resents_of_eq {I : MultigraphInstance n m} {U : UnitBundles I} {X Y : Alloc n m} {x z : Fin n}
    (h : Y x = X x) : Resents U Y x z ↔ Resents U X x z := by
  unfold Resents; rw [h]

theorem F1_pre {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hE : InMainCaseE U X) (s t : Fin n) (hst : Resents U X s t)
    (hlt : I.v t (X t) < I.v t (Aset U X t ∪ U.b s t)) :
    let Y := padR I.graph U.a U.b (updateU1 U X s t)
    IsHeightOne U Y ∧ ∃ s t : Fin n, IsSupportPair U Y s t ∧
      (∀ x, x ≠ t → HoldsExactlyOneUnit U Y x) ∧ (∀ y, ¬ Resents U Y t y) ∧
      (∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t s)) ∧
      ∃ p' q' : Fin n, p' ≠ s ∧ p' ≠ t ∧ q' ≠ s ∧ q' ≠ t ∧ WeakMostResents U Y p' q' := by
  intro Y
  have hH : IsHeightOne U X := hE.1.2
  have hS := hE.1.1.2
  have hXt : X t = U.a t s := hH.1.2.2.2 s t hst
  have hAppl : U1W.U1App U X s t :=
    ⟨hH, hst, hXt, by rw [Finset.union_comm]; exact hlt⟩
  have hsp : IsSupportPair U (updateU1 U X s t) s t :=
    ⟨U1W.hij hAppl, U1W.not_res_i hAppl hI, U1W.not_res_j hAppl hI, Or.inl (U1W.upd_i X s t)⟩
  have htno : ∀ y, ¬ Resents U (updateU1 U X s t) t y :=
    fun y h => hH.2 s t y hst (U1W.resents_sub hAppl hI h)
  have hnew : ∀ x y, Resents U (updateU1 U X s t) x y → Resents U X x y :=
    fun x y h => U1W.resents_sub hAppl hI h
  have hH1 : IsHeightOne U (updateU1 U X s t) := U1W.heightOne hAppl hI
  set X1 := updateU1 U X s t with hX1
  have hts : t ≠ s := Ne.symm hst.1
  have hX1s : X1 s = U.a s t := by simp [hX1, updateU1]
  have hX1o : ∀ x, x ≠ s → x ≠ t → X1 x = X x := by
    intro x hxs hxt; simp [hX1, updateU1, Function.update_of_ne hxs, Function.update_of_ne hxt]
  have has : (U.a s t).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := hst.2; rw [hne] at this
    linarith [I.mono s _ _ (Finset.empty_subset (X s))]
  have hX1s0 : X1 s ≠ ∅ := by rw [hX1s]; exact has.ne_empty
  have hYH : IsHeightOne U Y := padR_heightOne X1 hH1
  have hRY : Resents U Y = Resents U X1 := padR_resents X1 hH1.1
  have hYs : Y s = X1 s := padR_of_ne X1 s hX1s0
  refine ⟨hYH, s, t, ⟨hsp.1, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [isResented_congr hRY]; exact hsp.2.1
  · rw [isResented_congr hRY]; exact hsp.2.2.1
  · left; rw [hYs, hX1s]
  · intro x hxt
    by_cases hxs : x = s
    · subst hxs; exact ⟨t, hts, Or.inl (by rw [hYs, hX1s])⟩
    have e := hX1o x hxs hxt
    rcases hS x with h0 | hh
    · apply padR_heo X1 x (by rw [e, h0])
      refine ⟨s, Ne.symm hxs, hX1s0, ?_⟩
      rw [hX1s, Eij_comm]
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left (a_sub U s t) (Eij_disj I.graph s (Ne.symm hxt)))
    · have h1 : HoldsExactlyOneUnit U X1 x := (heo_congr e).2 hh
      exact (heo_congr (padR_of_heo X1 x h1)).2 h1
  · intro y; rw [hRY]; exact htno y
  · apply unit_le U t _ _ (I.mono _ _ _ (Finset.empty_subset _))
    intro y hyt
    have hn : ¬ Resents U X t y := hH.2 s t y hst
    unfold Resents at hn; push Not at hn
    rw [← hXt]; exact hn (Ne.symm hyt)
  ·
    have hD : ¬ CondD U X := hE.2.2.2.2.1
    unfold CondD at hD; push Not at hD
    obtain ⟨p1, p2, ⟨x1, hx1⟩, ⟨x2, hx2⟩, hp12⟩ := hD
    obtain ⟨p', hp's, x, hx⟩ : ∃ p', p' ≠ s ∧ ∃ x, Resents U X p' x := by
      by_cases h1 : p1 = s
      · exact ⟨p2, fun h => hp12 (h1.trans h.symm), x2, hx2⟩
      · exact ⟨p1, h1, x1, hx1⟩
    obtain ⟨q', -, hq'⟩ := Finset.exists_max_image Finset.univ (fun j => I.v p' (U.a p' j))
      ⟨p', Finset.mem_univ _⟩
    have hq'max : ∀ j, I.v p' (U.a p' j) ≤ I.v p' (U.a p' q') := fun j => hq' j (Finset.mem_univ _)
    have hpq : Resents U X p' q' := by
      refine ⟨?_, lt_of_lt_of_le hx.2 (hq'max x)⟩
      intro h; subst h
      have := lt_of_lt_of_le hx.2 (hq'max x)
      rw [a_self] at this
      linarith [I.mono p' _ _ (Finset.empty_subset (X p'))]
    have hp't : p' ≠ t := by
      intro h; subst h; exact hH.2 s p' q' hst hpq
    have hq's : q' ≠ s := by
      intro h; subst h; exact hH.2 p' q' t hpq hst
    have hq't : q' ≠ t := by
      intro h; subst h; exact hp's (resent_unique hH.1 hpq hst)
    have hpq1 : Resents U X1 p' q' := (resents_of_eq (hX1o p' hp's hp't)).2 hpq
    have hpqY : Resents U Y p' q' := by rw [hRY]; exact hpq1
    refine ⟨p', q', hp's, hp't, hq's, hq't, ?_, ?_, hYH.1.2.2.2 p' q' hpqY, hq'max⟩
    · rw [isResented_congr hRY]
      rintro ⟨z, hz⟩
      exact hH.2 z p' q' (hnew z p' hz) hpq
    · intro w hw; rw [hRY] at hw
      exact hH.2 p' q' w hpq (hnew q' w hw)

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

theorem acyclic_of_rank {V : Type*} (G : SimpleGraph V) (P : V → V) (rk : V → ℕ)
    (h : ∀ u v, G.Adj u v → (P u = v ∧ rk v < rk u) ∨ (P v = u ∧ rk u < rk v)) :
    G.IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨u, hu, hmax⟩ := c.support.toFinset.exists_max_image rk ⟨v, by simp⟩
  have hu' : u ∈ c.support := List.mem_toFinset.1 hu
  have hmax' : ∀ x ∈ (c.rotate u hu').support, rk x ≤ rk u := by
    intro x hx
    rw [SimpleGraph.Walk.mem_support_rotate_iff] at hx
    exact hmax x (List.mem_toFinset.2 hx)
  have hc' := hc.rotate hu'
  generalize c.rotate u hu' = c' at hc' hmax'
  cases c' with
  | nil => exact hc'.ne_nil rfl
  | cons h1 p =>
    rename_i v1
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hc'
    have hv1 : rk v1 ≤ rk u := hmax' v1 (by simp)
    have huv1 : u ≠ v1 := G.ne_of_adj h1

    have key : ∀ (q : G.Walk u v1), q = p.reverse → False := by
      intro q hq
      cases q with
      | nil => exact huv1 rfl
      | cons h2 q' =>
        rename_i w
        have hw_mem : w ∈ p.support := by
          have : w ∈ p.reverse.support := by rw [← hq]; simp
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
        have hw : rk w ≤ rk u := hmax' w (by simp [hw_mem])
        have hedge : s(u, w) ∈ p.edges := by
          have : s(u, w) ∈ p.reverse.edges := by rw [← hq]; simp
          rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
        have hwv1 : w ≠ v1 := by
          intro e; subst e; exact hc'.2 hedge
        have e1 : P u = v1 := by
          rcases h u v1 h1 with ⟨e, -⟩ | ⟨-, hlt⟩
          · exact e
          · omega
        have e2 : P u = w := by
          rcases h u w h2 with ⟨e, -⟩ | ⟨-, hlt⟩
          · exact e
          · omega
        exact hwv1 (e2.symm.trans e1)
    exact key _ rfl

variable {n m : ℕ} {I : MultigraphInstance n m}

theorem forest_of {U : UnitBundles I} {Y X' : Alloc n m} (hY : IsHeightOne U Y) (h0 : Fin n)
    (hR : ∀ y z, Resents U X' y z →
      (Resents U Y y z ∧ y ≠ h0 ∧ z ≠ h0) ∨ (y = h0 ∧ ¬ IsResented U Y z)) :
    ResentForest U X' ∧ ¬ IsResented U X' h0 ∧
      (∀ x y z, Resents U X' x y → Resents U X' y z → x = h0 ∨ y = h0 ∨ z = h0) := by
  classical

  let par : Fin n → Fin n := fun x => if h : IsResented U Y x then Classical.choose h else h0
  have hpar : ∀ x, IsResented U Y x → Resents U Y (par x) x := by
    intro x hx; simp only [par, dif_pos hx]; exact Classical.choose_spec hx
  let P : Fin n → Fin n := fun x => if x = h0 then h0 else if IsResented U Y x then par x else h0
  let rk : Fin n → ℕ := fun x => if x = h0 then 0 else if IsResented U Y x then 2 else 1
  have hnot0 : ¬ IsResented U X' h0 := by
    rintro ⟨y, hy⟩
    rcases hR y h0 hy with ⟨-, -, h⟩ | ⟨e, -⟩
    · exact h rfl
    · exact hy.1 e
  refine ⟨⟨?_, ?_⟩, hnot0, ?_⟩
  · apply acyclic_of_rank _ P rk
    intro u v huv
    rw [SimpleGraph.fromRel_adj] at huv
    obtain ⟨-, huv⟩ := huv

    have arc : ∀ y z, Resents U X' y z →
        (P z = y ∧ rk y < rk z) := by
      intro y z hyz
      rcases hR y z hyz with ⟨h1, hy0, hz0⟩ | ⟨rfl, hz⟩
      · have hzres : IsResented U Y z := ⟨y, h1⟩
        have hynot : ¬ IsResented U Y y := resenter_not_resented hY h1
        have hp : par z = y := resent_unique hY.1 (hpar z hzres) h1
        simp only [P, rk, if_neg hz0, if_pos hzres, hp, if_neg hy0, if_neg hynot]
        exact ⟨trivial, by norm_num⟩
      · have hz0 : z ≠ y := fun e => hyz.1 e.symm
        simp only [P, rk, if_neg hz0, if_neg hz, if_pos rfl]
        exact ⟨trivial, by norm_num⟩
    rcases huv with h | h
    · right; exact arc u v h
    · left; exact arc v u h
  · intro u w h1 h2
    rcases hR u w h1 with ⟨a1, -, -⟩ | ⟨rfl, b1⟩ <;> rcases hR w u h2 with ⟨a2, -, -⟩ | ⟨rfl, b2⟩
    · exact hY.1.2.2.1.2 u w a1 a2
    · exact hnot0 ⟨u, h1⟩
    · exact hnot0 ⟨w, h2⟩
    · exact h1.1 rfl
  · intro x y z h1 h2
    rcases hR x y h1 with ⟨a1, -, hy⟩ | ⟨rfl, -⟩
    · rcases hR y z h2 with ⟨a2, -, -⟩ | ⟨rfl, -⟩
      · exact absurd a2 (hY.2 x y z a1)
      · right; left; rfl
    · left; rfl

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m}

lemma Eij_disj_of_ne {Γ : Multigraph n m} {x y c d : Fin n} (hc : x ≠ c) (hd : x ≠ d) :
    Disjoint (Γ.Eij x y) (Γ.Eij c d) :=
  Finset.disjoint_of_subset_left (Eij_subset_E Γ x y) (E_disj_Eij Γ hc hd)

def Four (U : UnitBundles I) (y z : Fin n) (B : Finset (Fin m)) : Prop :=
  B = U.a y z ∨ B = U.b y z ∨ B = U.a z y ∨ B = U.b z y

lemma four_sub (U : UnitBundles I) {y z : Fin n} {B : Finset (Fin m)} (h : Four U y z B) :
    B ⊆ I.graph.Eij y z := by
  rcases h with rfl | rfl | rfl | rfl
  · exact a_sub U y z
  · exact b_sub U y z
  · rw [Eij_comm]; exact a_sub U z y
  · rw [Eij_comm]; exact b_sub U z y

lemma four_le_a (U : UnitBundles I) {y z : Fin n} {B : Finset (Fin m)} (h : Four U y z B) :
    I.v y B ≤ I.v y (U.a y z) := by
  have h3 := le_a_ij U y z
  rcases h with rfl | rfl | rfl | rfl
  · exact le_refl _
  · exact h3.2.2
  · exact h3.1
  · exact h3.2.1

lemma unit_cases (U : UnitBundles I) {B : Finset (Fin m)} (hB : U.IsUnit B) (y : Fin n) :
    B ∩ I.graph.E y = ∅ ∨ ∃ z, z ≠ y ∧ Four U y z B := by
  obtain ⟨p, q, hpq, hB⟩ := hB
  by_cases hp : p = y
  · subst hp; right; refine ⟨q, Ne.symm hpq, ?_⟩
    rcases hB with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  by_cases hq : q = y
  · subst hq; right; refine ⟨p, hp, ?_⟩
    rcases hB with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  left
  have hsub : B ⊆ I.graph.Eij p q := by
    rcases hB with rfl | rfl
    · exact a_sub U p q
    · exact b_sub U p q
  exact Finset.disjoint_iff_inter_eq_empty.1
    (Finset.disjoint_of_subset_left hsub (E_disj_Eij I.graph (Ne.symm hp) (Ne.symm hq)).symm)

lemma unitary2_of (U : UnitBundles I) (W : Alloc n m) (y : Fin n) (c : ℝ)
    (h0 : I.v y ∅ ≤ c)
    (h : ∀ z, z ≠ y → ∀ B, Four U y z B → Disjoint B (allocated W) → I.v y B ≤ c) :
    ∀ B, U.IsUnit B → Disjoint B (allocated W) → I.v y B ≤ c := by
  intro B hB hd
  rcases unit_cases U hB y with he | ⟨z, hzy, hf⟩
  · rw [I.supported y B, he]; exact h0
  · exact h z hzy B hf hd

lemma caseC {U : UnitBundles I} {Y : Alloc n m} (hO : IsOrientation I.graph Y) (hU : IsUnitary U Y)
    {y z : Fin n} {B : Finset (Fin m)} (hf : Four U y z B) (hd : Disjoint B (U.a z y)) :
    I.v y B ≤ I.v y (Y y) := by
  have hbX := b_le_X hO hU z y
  rcases hf with rfl | rfl | rfl | rfl
  · have hsub : U.a y z ⊆ U.b z y := by
      rw [← E_sdiff_a U z y, Eij_comm]
      exact Finset.subset_sdiff.2 ⟨a_sub U y z, hd⟩
    exact le_trans (I.mono _ _ _ hsub) hbX
  · exact le_trans (b_le_ji U y z).2 hbX
  · have : U.a z y = ∅ := Finset.disjoint_self_iff_empty _ |>.1 hd
    rw [this]; exact I.mono _ _ _ (Finset.empty_subset _)
  · exact hbX

lemma inter_sub_of_eq {S T B : Finset (Fin m)} (h : S ∩ T = B) : B ⊆ S := by
  rw [← h]; exact Finset.inter_subset_left

lemma choose_cover {U : UnitBundles I} {W : Alloc n m} (hO : IsOrientation I.graph W) {i z : Fin n}
    (hzi : z ≠ i) (hi : W i ∩ I.graph.Eij i z = ∅)
    (hz : W z ∩ I.graph.Eij z i = U.a z i ∨ W z ∩ I.graph.Eij z i = U.b i z ∨
      W z ∩ I.graph.Eij z i = ∅)
    {B : Finset (Fin m)} (hf : Four U i z B) (hd : Disjoint B (allocated W)) :
    ∃ C, FreeCandidate U W i C ∧ I.v i B ≤ I.v i C := by
  have dI : ∀ C, C ⊆ I.graph.Eij i z → Disjoint C (W i) := by
    intro C hC; rw [Finset.disjoint_left]; intro g hg hgW
    have : g ∈ W i ∩ I.graph.Eij i z := Finset.mem_inter.2 ⟨hgW, hC hg⟩
    rw [hi] at this; simp at this
  have dZ : ∀ C, C ⊆ I.graph.Eij i z → Disjoint C (W z ∩ I.graph.Eij z i) → Disjoint C (W z) := by
    intro C hC hCd; rw [Finset.disjoint_left]; intro g hg hgW
    exact Finset.disjoint_left.1 hCd hg (Finset.mem_inter.2 ⟨hgW, by rw [Eij_comm]; exact hC hg⟩)
  rcases hz with h | h | h
  ·
    have hbsub : U.b z i ⊆ I.graph.Eij i z := by rw [Eij_comm]; exact b_sub U z i
    refine ⟨U.b z i, ⟨⟨z, hzi, Or.inr rfl⟩, unalloc_of hO hbsub (dI _ hbsub)
      (dZ _ hbsub (by rw [h]; exact (U.disjoint z i).symm))⟩, ?_⟩
    have hdA : Disjoint B (U.a z i) := by
      have : U.a z i ⊆ allocated W := by
        intro g hg
        simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨z, inter_sub_of_eq h hg⟩
      exact Finset.disjoint_of_subset_right this hd
    rcases hf with rfl | rfl | rfl | rfl
    · apply I.mono
      rw [← E_sdiff_a U z i, Eij_comm]
      exact Finset.subset_sdiff.2 ⟨a_sub U i z, hdA⟩
    · exact (b_le_ji U i z).2
    · have : U.a z i = ∅ := Finset.disjoint_self_iff_empty _ |>.1 hdA
      rw [this]; exact I.mono _ _ _ (Finset.empty_subset _)
    · exact le_refl _
  ·
    refine ⟨U.a i z, ⟨⟨z, hzi, Or.inl rfl⟩, unalloc_of hO (a_sub U i z) (dI _ (a_sub U i z))
      (dZ _ (a_sub U i z) (by rw [h]; exact U.disjoint i z))⟩, four_le_a U hf⟩
  · refine ⟨U.a i z, ⟨⟨z, hzi, Or.inl rfl⟩, unalloc_of hO (a_sub U i z) (dI _ (a_sub U i z))
      (dZ _ (a_sub U i z) (by rw [h]; exact Finset.disjoint_empty_right _))⟩, four_le_a U hf⟩

lemma holds_single (U : UnitBundles I) {W : Alloc n m} {y z0 : Fin n} (hz0 : z0 ≠ y)
    (hW : W y = U.a y z0 ∨ W y = U.b z0 y) :
    ∀ z, z ≠ y → Holds I.graph W y z (U.a y z) ∨ Holds I.graph W y z (U.b z y) ∨
      Holds I.graph W y z ∅ := by
  intro z hzy
  have hsub : W y ⊆ I.graph.Eij y z0 := by
    rcases hW with h | h <;> rw [h]
    · exact a_sub U y z0
    · rw [Eij_comm]; exact b_sub U z0 y
  unfold Holds
  by_cases hz : z = z0
  · subst hz
    rw [Finset.inter_eq_left.2 hsub]
    rcases hW with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · right; right
    exact Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left hsub (Eij_disj I.graph y (Ne.symm hz)))

lemma mem_Dset (U : UnitBundles I) (X : Alloc n m) (j : Fin n) (g : Fin m) :
    g ∈ Dset U X j ↔ ∃ x, IsResented U X x ∧ g ∈ U.b x j := by
  simp [Dset, resentedSet]

lemma Dset_sub_E (U : UnitBundles I) (X : Alloc n m) (j : Fin n) : Dset U X j ⊆ I.graph.E j := by
  intro g hg
  obtain ⟨x, -, hx⟩ := (mem_Dset U X j g).1 hg
  exact Eij_subset_E' I.graph x j (b_sub U x j hx)

lemma Dset_inter (U : UnitBundles I) (X : Alloc n m) (j z : Fin n) :
    Dset U X j ∩ I.graph.Eij j z = if IsResented U X z then U.b z j else ∅ := by
  ext g
  simp only [Finset.mem_inter, mem_Dset]
  constructor
  · rintro ⟨⟨x, hx, hg⟩, hgE⟩
    have hxz : x = z := by
      by_contra hne
      have h1 : g ∈ I.graph.Eij j x := by rw [Eij_comm]; exact b_sub U x j hg
      exact Finset.disjoint_left.1 (Eij_disj I.graph j hne) h1 hgE
    subst hxz; rw [if_pos hx]; exact hg
  · intro h
    split_ifs at h with hz
    · exact ⟨⟨z, hz, h⟩, by rw [Eij_comm]; exact b_sub U z j h⟩
    · simp at h

lemma mem_allocated {X : Alloc n m} {g : Fin m} : g ∈ allocated X ↔ ∃ y, g ∈ X y := by
  simp [allocated]

lemma sub_allocated (X : Alloc n m) (y : Fin n) : X y ⊆ allocated X := by
  intro g hg; exact mem_allocated.2 ⟨y, hg⟩

lemma isAllocation_update_free {X : Alloc n m} (hX : IsAllocation X) {i : Fin n}
    {B : Finset (Fin m)} (hi : X i = ∅) (hB : Disjoint B (allocated X)) :
    IsAllocation (Function.update X i B) := by
  intro y z hyz
  by_cases hy : y = i
  · subst hy
    rw [Function.update_self, Function.update_of_ne (Ne.symm hyz)]
    exact Finset.disjoint_of_subset_right (sub_allocated X z) hB
  by_cases hz : z = i
  · subst hz
    rw [Function.update_self, Function.update_of_ne hyz]
    exact (Finset.disjoint_of_subset_right (sub_allocated X y) hB).symm
  rw [Function.update_of_ne hy, Function.update_of_ne hz]
  exact hX hyz

lemma allocated_update_sub {X : Alloc n m} {i : Fin n} {B : Finset (Fin m)} :
    allocated X ⊆ allocated (Function.update X i B) ∪ X i := by
  intro g hg
  obtain ⟨y, hy⟩ := mem_allocated.1 hg
  by_cases hyi : y = i
  · subst hyi; exact Finset.mem_union_right _ hy
  · exact Finset.mem_union_left _ (mem_allocated.2 ⟨y, by rw [Function.update_of_ne hyi]; exact hy⟩)

lemma not_resents_val {U : UnitBundles I} {X : Alloc n m} {y z : Fin n} (hyz : y ≠ z)
    (h : ¬ Resents U X y z) : I.v y (U.a y z) ≤ I.v y (X y) := by
  unfold Resents at h; push Not at h; exact h hyz

lemma heo_eq_inter {U : UnitBundles I} {W : Alloc n m} {z i : Fin n}
    (hh : HoldsExactlyOneUnit U W z) (hne : (W z ∩ I.graph.Eij z i).Nonempty) :
    W z ∩ I.graph.Eij z i = W z := by
  obtain ⟨w, hwz, hw⟩ := hh
  have hsub : W z ⊆ I.graph.Eij z w := by
    rcases hw with h | h <;> rw [h]
    · exact a_sub U z w
    · rw [Eij_comm]; exact b_sub U w z
  have hwi : w = i := by
    by_contra hne'
    obtain ⟨g, hg⟩ := hne
    rw [Finset.mem_inter] at hg
    exact Finset.disjoint_left.1 (Eij_disj I.graph z hne') (hsub hg.1) hg.2
  subst hwi
  exact Finset.inter_eq_left.2 hsub

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

lemma indiff (hI : I.Cancelable) (U : UnitBundles I) (q : Fin n)
    (h : ∀ z, I.v q (U.a q z) ≤ I.v q ∅) (S : Finset (Fin m)) : I.v q S ≤ I.v q ∅ := by
  have h2 := comp_le I hI q S ∅ (fun j => by
    rw [Finset.empty_inter]
    have hab : I.v q (U.a q j ∪ U.b q j) ≤ I.v q (∅ ∪ ∅) :=
      obs21 (hI q) (h j) (le_trans (U.a_ge_b q j) (h j))
        (by simp only [Finset.union_empty]; exact U.disjoint q j)
    rw [U.cover, Finset.union_empty] at hab
    exact le_trans (I.mono _ _ _ Finset.inter_subset_right) hab)
  exact h2

lemma fromRel_mono {V : Type*} {r r' : V → V → Prop} (h : ∀ a b, r a b → r' a b) :
    SimpleGraph.fromRel r ≤ SimpleGraph.fromRel r' := by
  intro a b hab
  rw [SimpleGraph.fromRel_adj] at hab ⊢
  exact ⟨hab.1, hab.2.imp (h a b) (h b a)⟩

theorem heightOne_of {X Y : Alloc n m} (hH : IsHeightOne U X) (hO : IsOrientation I.graph Y)
    (hpat : ∀ y z, z ≠ y → Holds I.graph Y y z (U.a y z) ∨ Holds I.graph Y y z (U.b z y) ∨
      Holds I.graph Y y z ∅)
    (hR : ∀ y z, Resents U Y y z → Resents U X y z ∧ Y z = X z ∧ I.v y (X y) ≤ I.v y (Y y)) :
    IsHeightOne U Y := by
  have hB := hH.1
  have hun : IsUnitary U Y := by
    intro y
    refine ⟨fun z hz => hpat y z hz, ?_⟩
    apply unitary2_of U Y y _ (I.mono _ _ _ (Finset.empty_subset _))
    intro z hzy C hf hd
    by_cases hr : Resents U Y y z
    · obtain ⟨hrx, hzeq, hval⟩ := hR y z hr
      have hXz : X z = U.a z y := hB.2.2.2 y z hrx
      have hdz : Disjoint C (U.a z y) := by
        rw [← hXz, ← hzeq]; exact Finset.disjoint_of_subset_right (sub_allocated Y z) hd
      exact le_trans (caseC hB.1 hB.2.1 hf hdz) hval
    · exact le_trans (four_le_a U hf) (not_resents_val (Ne.symm hzy) hr)
  refine ⟨⟨hO, hun, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact hB.2.2.1.1.anti (fromRel_mono (fun a b h => (hR a b h).1))
  · intro u w h1 h2
    exact hB.2.2.1.2 u w (hR u w h1).1 (hR w u h2).1
  · intro i j hij
    obtain ⟨h1, h2, -⟩ := hR i j hij
    rw [h2]; exact hB.2.2.2 i j h1
  · intro u w z h1 h2
    exact hH.2 u w z (hR u w h1).1 (hR w z h2).1

structure D1Inv (U : UnitBundles I) (X : Alloc n m) (s t : Fin n) : Prop where
  hH : IsHeightOne U X
  hsp : IsSupportPair U X s t
  heo : ∀ x, x ≠ t → HoldsExactlyOneUnit U X x
  tnr : ∀ y, ¬ Resents U X t y
  tmax : ∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t s)
  wit : ∃ p' q' : Fin n, p' ≠ s ∧ p' ≠ t ∧ q' ≠ s ∧ q' ≠ t ∧ p' ≠ q' ∧ WeakMostResents U X p' q'

noncomputable def tBundle (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (x t : Fin n) : Finset (Fin m) :=
  if X t ∩ Γ.Eij t x = a t x then b t x else a x t

noncomputable def tY (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))
    (X : Alloc n m) (x t : Fin n) : Alloc n m :=
  Function.update X x (tBundle Γ a b X x t)

theorem trickT (hI : I.Cancelable) {X : Alloc n m} {x t : Fin n} (hH : IsHeightOne U X)
    (hxt : x ≠ t) (hxnr : ¬ IsResented U X x) (hx0 : X x = ∅)
    (hind : ∀ z, I.v x (U.a x z) ≤ I.v x ∅) (htnr : ¬ IsResented U X t)
    (heo : ∀ y, y ≠ t → y ≠ x → HoldsExactlyOneUnit U X y) :
    IsHeightOne U (tY I.graph U.a U.b X x t) ∧ IsSupportPair U (tY I.graph U.a U.b X x t) x t ∧
      (∀ y, y ≠ t → HoldsExactlyOneUnit U (tY I.graph U.a U.b X x t) y) ∧
      ∀ y, ¬ Resents U (tY I.graph U.a U.b X x t) x y := by
  have hO := hH.1.1
  set B := tBundle I.graph U.a U.b X x t with hBdef
  set Y := tY I.graph U.a U.b X x t with hY
  have hBc : B = U.a x t ∨ B = U.b t x := by
    rw [hBdef]; unfold tBundle; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hBsub : B ⊆ I.graph.Eij x t := by
    rcases hBc with h | h <;> rw [h]
    · exact a_sub U x t
    · rw [Eij_comm]; exact b_sub U t x
  have hBfree : Disjoint B (allocated X) := by
    apply unalloc_of hO hBsub
    · rw [hx0]; exact Finset.disjoint_empty_right _
    · rw [Finset.disjoint_left]
      intro g hgB hgX
      have hgt : g ∈ X t ∩ I.graph.Eij t x :=
        Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact hBsub hgB⟩
      by_cases hc : X t ∩ I.graph.Eij t x = U.a t x
      · have hB' : B = U.b t x := by rw [hBdef]; unfold tBundle; rw [if_pos hc]
        rw [hc] at hgt; rw [hB'] at hgB
        exact Finset.disjoint_left.1 (U.disjoint t x) hgt hgB
      · have hB' : B = U.a x t := by rw [hBdef]; unfold tBundle; rw [if_neg hc]
        rw [hB'] at hgB
        rcases (hH.1.2.1 t).1 x hxt with h | h | h <;> unfold Holds at h
        · exact hc h
        · rw [h] at hgt; exact Finset.disjoint_left.1 (U.disjoint x t) hgB hgt
        · rw [h] at hgt; simp at hgt
  have hYx : Y x = B := by rw [hY]; unfold tY; rw [Function.update_self]
  have hYo : ∀ y, y ≠ x → Y y = X y := by
    intro y hy; rw [hY]; unfold tY; rw [Function.update_of_ne hy]
  have hYO : IsOrientation I.graph Y := by
    refine ⟨isAllocation_update_free hO.1 hx0 hBfree, fun y => ?_⟩
    by_cases hy : y = x
    · subst hy; rw [hYx]; exact hBsub.trans (Eij_subset_E _ _ _)
    · rw [hYo y hy]; exact hO.2 y
  have hxres : ∀ z, ¬ Resents U Y x z := by
    intro z hz
    have h1 := hz.2
    rw [hYx] at h1
    have h2 := hind z
    have h3 : I.v x ∅ ≤ I.v x B := I.mono _ _ _ (Finset.empty_subset _)
    linarith
  have hRY : ∀ y z, Resents U Y y z → Resents U X y z ∧ Y z = X z ∧ I.v y (X y) ≤ I.v y (Y y) := by
    intro y z h
    have hyx : y ≠ x := by rintro rfl; exact hxres z h
    have hrX : Resents U X y z := (resents_of_eq (hYo y hyx)).1 h
    have hzx : z ≠ x := by rintro rfl; exact hxnr ⟨y, hrX⟩
    exact ⟨hrX, hYo z hzx, by rw [hYo y hyx]⟩
  have hYH : IsHeightOne U Y := by
    apply heightOne_of hH hYO
    intro y z hzy
    by_cases hy : y = x
    · subst hy
      exact holds_single U (Ne.symm hxt) (by rw [hYx]; exact hBc) z hzy
    · unfold Holds; rw [hYo y hy]; exact (hH.1.2.1 y).1 z hzy
    exact hRY
  refine ⟨hYH, ⟨hxt, ?_, ?_, by rw [hYx]; exact hBc⟩, ?_, hxres⟩
  · rintro ⟨y, hy⟩; exact hxnr ⟨y, (hRY y x hy).1⟩
  · rintro ⟨y, hy⟩; exact htnr ⟨y, (hRY y t hy).1⟩
  · intro y hyt
    by_cases hy : y = x
    · subst hy; exact ⟨t, hxt.symm, by rw [hYx]; exact hBc⟩
    · exact (heo_congr (hYo y hy)).2 (heo y hyt hy)

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

noncomputable def rsCard (U : UnitBundles I) (X : Alloc n m) (s : Fin n) : ℕ :=
  (Finset.univ.filter fun z => Resents U X s z).card

lemma rsCard_lt {X Y : Alloc n m} {s q : Fin n} (hsub : ∀ z, Resents U Y s z → Resents U X s z)
    (hq : Resents U X s q) (hq' : ¬ Resents U Y s q) : rsCard U Y s < rsCard U X s := by
  unfold rsCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨q, by simpa using hq, by simpa using hq'⟩
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hsub z hz

lemma rsCard_le {X Y : Alloc n m} {s : Fin n} (hsub : ∀ z, Resents U Y s z → Resents U X s z) :
    rsCard U Y s ≤ rsCard U X s := by
  unfold rsCard
  apply Finset.card_le_card
  intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hsub z hz

lemma rsCard_le_n (X : Alloc n m) (s : Fin n) : rsCard U X s ≤ n := by
  unfold rsCard; exact (Finset.card_le_univ _).trans (by simp)

lemma orient_update_ts {Z : Alloc n m} (hO : IsOrientation I.graph Z) {t s : Fin n} (hts : t ≠ s)
    {B : Finset (Fin m)} (hB : B ⊆ I.graph.Eij t s) (hBs : Disjoint B (Z s)) :
    IsOrientation I.graph (Function.update Z t B) := by
  have hdisj : ∀ y, y ≠ t → Disjoint B (Z y) := by
    intro y hyt
    by_cases hys : y = s
    · subst hys; exact hBs
    · exact Finset.disjoint_of_subset_left (hB.trans (by rw [Eij_comm]))
        (Finset.disjoint_of_subset_right (hO.2 y)
          (E_disj_Eij I.graph hys hyt).symm)
  refine ⟨?_, ?_⟩
  · intro y z hyz
    by_cases hy : y = t
    · rw [hy] at hyz ⊢; rw [Function.update_self, Function.update_of_ne (Ne.symm hyz)]
      exact hdisj z (Ne.symm hyz)
    by_cases hz : z = t
    · rw [hz] at hyz ⊢; rw [Function.update_self, Function.update_of_ne hyz]
      exact (hdisj y hyz).symm
    rw [Function.update_of_ne hy, Function.update_of_ne hz]; exact hO.1 hyz
  · intro y
    by_cases hy : y = t
    · rw [hy, Function.update_self]; exact hB.trans (Eij_subset_E _ _ _)
    · rw [Function.update_of_ne hy]; exact hO.2 y

noncomputable def c1Alloc (U : UnitBundles I) (X : Alloc n m) (s t q : Fin n) : Alloc n m :=
  Function.update (updateU1 U X s q) t (U.a t s)

theorem c1_step (hI : I.Cancelable) {X : Alloc n m} {s t q : Fin n} (hinv : D1Inv U X s t)
    (hsq : Resents U X s q) (hlt : I.v q (X q) < I.v q (U.b q s ∪ Aset U X q)) :
    D1Inv U (c1Alloc U X s t q) s q ∧ rsCard U (c1Alloc U X s t q) s < rsCard U X s := by
  obtain ⟨hH, ⟨hst, hsnr, htnr, -⟩, heo, htres, htmax, hwit⟩ := hinv
  have hsq' : s ≠ q := hsq.1
  have hqt : q ≠ t := fun e => htnr ⟨s, e ▸ hsq⟩
  have hXq : X q = U.a q s := hH.1.2.2.2 s q hsq
  have hU1 : U1Applicable U X s q := ⟨hH, hsq, hXq, hlt⟩
  obtain ⟨hspZ, hqnoZ, hnew, hHZ, -⟩ := lemma_5_6 I hI U X s q hU1
  set Z := updateU1 U X s q with hZ
  set Y := c1Alloc U X s t q with hY
  have hZs : Z s = U.a s q := U1W.upd_i X s q
  have hZt : Z t = X t := U1W.upd_o X (Ne.symm hst) (Ne.symm hqt)
  have hYt : Y t = U.a t s := by rw [hY]; unfold c1Alloc; rw [Function.update_self]
  have hYo : ∀ y, y ≠ t → Y y = Z y := by
    intro y hy; rw [hY]; unfold c1Alloc; rw [Function.update_of_ne hy]
  have hYO : IsOrientation I.graph Y := by
    rw [hY]; unfold c1Alloc
    refine orient_update_ts hHZ.1.1 (Ne.symm hst) (a_sub U t s) ?_
    rw [hZs]
    exact Finset.disjoint_of_subset_left (by rw [Eij_comm]; exact a_sub U t s)
      (Finset.disjoint_of_subset_right (a_sub U s q) (Eij_disj I.graph s (Ne.symm hqt)))
  have htY : ∀ z, ¬ Resents U Y t z := by
    intro z hz
    have h1 := hz.2
    rw [hYt] at h1
    have := htmax _ (isUnit_a hz.1)
    linarith
  have hRYZ : ∀ y z, Resents U Y y z → Resents U Z y z := by
    intro y z h
    have hy : y ≠ t := by rintro rfl; exact htY z h
    exact (resents_of_eq (hYo y hy)).1 h
  have hRYX : ∀ y z, Resents U Y y z → Resents U X y z := fun y z h => hnew y z (hRYZ y z h)
  have hYH : IsHeightOne U Y := by
    apply heightOne_of hHZ hYO
    · intro y z hzy
      by_cases hy : y = t
      · rw [hy] at hzy ⊢; exact holds_single U hst (Or.inl hYt) z hzy
      · unfold Holds; rw [hYo y hy]; exact (hHZ.1.2.1 y).1 z hzy
    · intro y z h
      have hy : y ≠ t := by rintro rfl; exact htY z h
      have hz : z ≠ t := by intro e; rw [e] at h; exact htnr ⟨y, hRYX y t h⟩
      exact ⟨hRYZ y z h, hYo z hz, by rw [hYo y hy]⟩
  have hYs : Y s = U.a s q := by rw [hYo s hst, hZs]
  have hYq : Y q = Z q := hYo q hqt
  refine ⟨⟨hYH, ⟨hsq', fun ⟨y, hy⟩ => hsnr ⟨y, hRYX y s hy⟩,
      fun ⟨y, hy⟩ => hspZ.2.2.1 ⟨y, hRYZ y q hy⟩, Or.inl hYs⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hxq
    by_cases hxt : x = t
    · rw [hxt]; exact ⟨s, hst, Or.inl hYt⟩
    by_cases hxs : x = s
    · rw [hxs]; exact ⟨q, Ne.symm hsq', Or.inl hYs⟩
    have e : Y x = X x := by rw [hYo x hxt, hZ, U1W.upd_o X hxs hxq]
    rw [heo_congr e]
    exact heo x hxt
  · intro y h; exact hqnoZ y ((resents_of_eq hYq).1 h)
  · apply unit_le U q _ _ (I.mono _ _ _ (Finset.empty_subset _))
    intro y hyq
    rw [← hXq]; exact not_resents_val (Ne.symm hyq) (hH.2 s q y hsq)
  · obtain ⟨p', q', hp's, hp't, hq's, hq't, hpq, hW⟩ := hwit
    obtain ⟨hpnr, hqno, hXq', hmax⟩ := hW
    have hp'q : p' ≠ q := fun e => hpnr ⟨s, e ▸ hsq⟩
    have hq'q : q' ≠ q := by
      rintro rfl

      have h0 : X q' = ∅ := by
        have e : U.a q' p' = U.a q' s := by rw [← hXq', hXq]
        have hdis : Disjoint (U.a q' p') (U.a q' s) :=
          Finset.disjoint_of_subset_left (a_sub U q' p')
            (Finset.disjoint_of_subset_right (a_sub U q' s) (Eij_disj I.graph q' hp's))
        rw [hXq', e]; rw [e] at hdis; exact Finset.disjoint_self_iff_empty _ |>.1 hdis
      have hind : ∀ z, I.v q' (U.a q' z) ≤ I.v q' ∅ := by
        intro z
        by_cases hz : z = q'
        · subst hz; rw [a_self]
        rw [← h0]; exact not_resents_val (Ne.symm hz) (hqno z)
      have := indiff hI U q' hind (U.b q' s ∪ Aset U X q')
      rw [h0] at hlt; linarith
    refine ⟨p', q', hp's, hp'q, hq's, hq'q, hpq, fun ⟨y, hy⟩ => hpnr ⟨y, hRYX y p' hy⟩, ?_, ?_, hmax⟩
    · have hYq' : Y q' = X q' := by
        rw [hYo q' hq't, hZ, U1W.upd_o X hq's hq'q]
      intro w hw; exact hqno w ((resents_of_eq hYq').1 hw)
    · rw [hYo q' hq't, hZ, U1W.upd_o X hq's hq'q]; exact hXq'
  · apply rsCard_lt (fun z h => hRYX s z h) hsq
    intro h; have := h.2; rw [hYs] at this; exact lt_irrefl _ this

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

noncomputable def phiC2 (U : UnitBundles I) (X : Alloc n m) (t : Fin n) : ℕ :=
  (Finset.univ.filter fun p => I.v t (X t) < I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p))).card

lemma phiC2_le_n (X : Alloc n m) (t : Fin n) : phiC2 U X t ≤ n := by
  unfold phiC2; exact (Finset.card_le_univ _).trans (by simp)

lemma c2_pre {X : Alloc n m} {s t p q : Fin n} (hinv : D1Inv U X s t) (hps : p ≠ s) (hpt : p ≠ t)
    (hqs : q ≠ s) (hqt : q ≠ t) (hpq : p ≠ q) (hW : WeakMostResents U X p q)
    (hlt : I.v t (X t) < I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p))) : U2Pre U X s t p q :=
  ⟨hinv.hH, hinv.hsp, hpq, hps, hpt, hqs, hqt, hinv.heo, hW, hlt⟩

theorem c2_step (hI : I.Cancelable) {X : Alloc n m} {s t p q : Fin n} (hinv : D1Inv U X s t)
    (hpre : U2Pre U X s t p q) {B : Finset (Fin m)} (hB : IsChoose U (u2Assign U X t p q) q B)
    {X'' : Alloc n m} {len : ℕ}
    (hrun : ReduceTreesRun U (Function.update (u2Assign U X t p q) q B) q X'' len) :
    D1Inv U X'' s t ∧ rsCard U X'' s ≤ rsCard U X s ∧ phiC2 U X'' t < phiC2 U X t := by
  obtain ⟨-, -, hfull⟩ := S7.u2_full U hI hpre hB
  obtain ⟨hH, hsp, hone, hrs, hXt⟩ := hfull X'' len hrun
  have hW := ((lemma_7_3 I hI U X s t p q hpre B hB).2 X'' len hrun).2.2.2.2
  obtain ⟨-, -, hpq, hps, hpt, hqs, hqt, -, -, hval⟩ := hpre
  refine ⟨⟨hH, hsp, hone, fun y h => hinv.tnr y (hrs t y (Or.inl rfl) h), hinv.tmax,
    ⟨q, p, hqs, hqt, hps, hpt, Ne.symm hpq, hW⟩⟩,
    rsCard_le (fun z h => hrs s z (Or.inr rfl) h), ?_⟩
  unfold phiC2
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hval
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hXt]; exact lt_irrefl _
  · intro p' hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hXt] at hp' ⊢
    exact lt_trans hval hp'

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m}

noncomputable def c3Assign (U : UnitBundles I) (Y : Alloc n m) (i j k l t : Fin n) : Alloc n m :=
  fun y => if y = t then U.a t l else if y = l then U.a l j
    else if y = j then U.a j k ∪ Dset U Y j ∪ U.b t j
    else if y = k then U.a k i else if y = i then ∅ else Y y

structure C3Hyp (U : UnitBundles I) (Y : Alloc n m) (i j k l t : Fin n) : Prop where
  hH : IsHeightOne U Y
  hW : WeakMostResents U Y k i
  hik : i ≠ k
  hlj : Resents U Y l j
  hkl : k ≠ l
  hkt : k ≠ t
  hit : i ≠ t
  hil : i ≠ l
  hltt : l ≠ t
  htnr : ¬ IsResented U Y t
  htmax : ∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t l)
  hlt : I.v j (Y j) < I.v j (U.a j k ∪ Dset U Y j ∪ U.b t j)
  heo : ∀ x, x ≠ t → HoldsExactlyOneUnit U Y x
  hD : Disjoint (Dset U Y j) (allocated Y)

namespace C3Hyp

variable {U : UnitBundles I} {Y : Alloc n m} {i j k l t : Fin n} (h : C3Hyp U Y i j k l t)
include h

lemma hjl : j ≠ l := fun e => h.hlj.1 e.symm
lemma k_nr : ¬ IsResented U Y k := h.hW.1
lemma l_nr : ¬ IsResented U Y l := resenter_not_resented h.hH h.hlj
lemma j_res : IsResented U Y j := ⟨l, h.hlj⟩
lemma hkj : k ≠ j := fun e => h.k_nr (e ▸ h.j_res)
lemma hjt : j ≠ t := fun e => h.htnr (e ▸ h.j_res)
lemma hmax : ∀ z, I.v k (U.a k z) ≤ I.v k (U.a k i) := h.hW.2.2.2
lemma Yj : Y j = U.a j l := h.hH.1.2.2.2 l j h.hlj
lemma Yi : Y i = U.a i k := h.hW.2.2.1

lemma res_i {y : Fin n} (hr : Resents U Y y i) : y = k := by
  by_contra hyk
  have e : U.a i y = U.a i k := by rw [← h.hH.1.2.2.2 y i hr, h.Yi]
  obtain ⟨g, hg⟩ := resent_nonempty h.hH.1 hr
  exact Finset.disjoint_left.1 (Eij_disj I.graph i hyk) (a_sub U i y hg) (a_sub U i k (e ▸ hg))

lemma hij : i ≠ j := by
  intro e
  have := h.res_i (e ▸ h.hlj)
  exact h.hkl this.symm

lemma Wt : c3Assign U Y i j k l t t = U.a t l := by simp [c3Assign]
lemma Wl : c3Assign U Y i j k l t l = U.a l j := by simp [c3Assign, h.hltt]
lemma Wj : c3Assign U Y i j k l t j = U.a j k ∪ Dset U Y j ∪ U.b t j := by
  simp [c3Assign, h.hjl, h.hjt]
lemma Wk : c3Assign U Y i j k l t k = U.a k i := by simp [c3Assign, h.hkl, h.hkj, h.hkt]
lemma Wi : c3Assign U Y i j k l t i = ∅ := by simp [c3Assign, h.hil, h.hij, h.hik, h.hit]
lemma Wo {y : Fin n} (ht : y ≠ t) (hl : y ≠ l) (hj : y ≠ j) (hk : y ≠ k) (hi : y ≠ i) :
    c3Assign U Y i j k l t y = Y y := by simp [c3Assign, ht, hl, hj, hk, hi]

lemma vj (z : Fin n) : I.v j (U.a j z) ≤ I.v j (Y j) := by
  by_cases hz : z = j
  · subst hz; rw [a_self]; exact I.mono _ _ _ (Finset.empty_subset _)
  exact not_resents_val (Ne.symm hz) (h.hH.2 l j z h.hlj)

lemma vj' : I.v j (Y j) < I.v j (U.a j k ∪ Dset U Y j ∪ U.b t j) := h.hlt

lemma vi (z : Fin n) : I.v i (U.a i z) ≤ I.v i (U.a i k) := by
  by_cases hz : z = i
  · subst hz; rw [a_self]; exact I.mono _ _ _ (Finset.empty_subset _)
  rw [← h.Yi]; exact not_resents_val (Ne.symm hz) (h.hW.2.1 z)

lemma Wj_sub : U.a j k ∪ Dset U Y j ∪ U.b t j ⊆ I.graph.E j :=
  Finset.union_subset (Finset.union_subset ((a_sub U _ _).trans (Eij_subset_E _ _ _))
    (Dset_sub_E U Y _)) ((b_sub U _ _).trans (Eij_subset_E' _ _ _))

lemma W_inter_j (z : Fin n) (hz : z ≠ k) :
    (U.a j k ∪ Dset U Y j ∪ U.b t j) ∩ I.graph.Eij j z =
      if IsResented U Y z ∨ z = t then U.b z j else ∅ := by
  rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, Dset_inter]
  have h1 : U.a j k ∩ I.graph.Eij j z = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left (a_sub U j k) (Eij_disj I.graph j (Ne.symm hz)))
  rw [h1, Finset.empty_union]
  by_cases hzt : z = t
  · subst hzt
    rw [if_neg h.htnr, Finset.empty_union, if_pos (Or.inr rfl)]
    exact Finset.inter_eq_left.2 (by rw [Eij_comm]; exact b_sub U _ _)
  · have h2 : U.b t j ∩ I.graph.Eij j z = ∅ := by
      have hb : U.b t j ⊆ I.graph.Eij j t := by rw [Eij_comm]; exact b_sub U t j
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left hb (Eij_disj I.graph j (Ne.symm hzt)))
    rw [h2, Finset.union_empty]
    by_cases hr : IsResented U Y z
    · rw [if_pos hr, if_pos (Or.inl hr)]
    · rw [if_neg hr, if_neg (by tauto)]

lemma W_inter_jk : (U.a j k ∪ Dset U Y j ∪ U.b t j) ∩ I.graph.Eij j k = U.a j k := by
  rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, Dset_inter,
    if_neg h.k_nr, Finset.union_empty]
  have hb : U.b t j ⊆ I.graph.Eij j t := by rw [Eij_comm]; exact b_sub U t j
  have h2 : U.b t j ∩ I.graph.Eij j k = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left hb (Eij_disj I.graph j h.hkt.symm))
  rw [h2, Finset.union_empty]
  exact Finset.inter_eq_left.2 (a_sub U _ _)

lemma Wsub (y : Fin n) : c3Assign U Y i j k l t y ⊆ I.graph.E y := by
  by_cases ht : y = t
  · subst ht; rw [h.Wt]; exact (a_sub U _ _).trans (Eij_subset_E _ _ _)
  by_cases hl : y = l
  · subst hl; rw [h.Wl]; exact (a_sub U _ _).trans (Eij_subset_E _ _ _)
  by_cases hj : y = j
  · subst hj; rw [h.Wj]; exact h.Wj_sub
  by_cases hk : y = k
  · subst hk; rw [h.Wk]; exact (a_sub U _ _).trans (Eij_subset_E _ _ _)
  by_cases hi : y = i
  · subst hi; rw [h.Wi]; exact Finset.empty_subset _
  rw [h.Wo ht hl hj hk hi]; exact h.hH.1.1.2 y

lemma Walloc : IsAllocation (c3Assign U Y i j k l t) := by
  have hO := h.hH.1.1

  have hWjl : (U.a j k ∪ Dset U Y j ∪ U.b t j) ∩ I.graph.Eij j l = ∅ := by
    rw [h.W_inter_j l h.hkl.symm, if_neg (by rintro (h1 | h1); exact h.l_nr h1; exact h.hltt h1)]
  have dTL : Disjoint (U.a t l) (U.a l j) := by
    have ha : U.a t l ⊆ I.graph.Eij l t := by rw [Eij_comm]; exact a_sub U t l
    exact Finset.disjoint_of_subset_left ha
      (Finset.disjoint_of_subset_right (a_sub U l j) (Eij_disj I.graph l h.hjt.symm))
  have dTJ : Disjoint (U.a t l) (U.a j k ∪ Dset U Y j ∪ U.b t j) :=
    Finset.disjoint_of_subset_left (a_sub U t l)
      (Finset.disjoint_of_subset_right h.Wj_sub (E_disj_Eij I.graph h.hjt h.hjl).symm)
  have dTK : Disjoint (U.a t l) (U.a k i) :=
    Finset.disjoint_of_subset_left (a_sub U t l)
      (Finset.disjoint_of_subset_right (a_sub U k i)
        (Eij_disj_of_ne (Ne.symm h.hkt) h.hit.symm))
  have dLJ : Disjoint (U.a l j) (U.a j k ∪ Dset U Y j ∪ U.b t j) := by
    rw [Finset.disjoint_left]; intro g hg hgW
    have : g ∈ (U.a j k ∪ Dset U Y j ∪ U.b t j) ∩ I.graph.Eij j l :=
      Finset.mem_inter.2 ⟨hgW, by rw [Eij_comm]; exact a_sub U l j hg⟩
    rw [hWjl] at this; simp at this
  have dLK : Disjoint (U.a l j) (U.a k i) :=
    Finset.disjoint_of_subset_left (a_sub U l j)
      (Finset.disjoint_of_subset_right (a_sub U k i) (Eij_disj_of_ne h.hkl.symm h.hil.symm))
  have dJK : Disjoint (U.a j k ∪ Dset U Y j ∪ U.b t j) (U.a k i) :=
    Finset.disjoint_of_subset_left h.Wj_sub
      (Finset.disjoint_of_subset_right (a_sub U k i) (E_disj_Eij I.graph h.hkj.symm h.hij.symm))
  have dGen : ∀ y, y ≠ t → y ≠ l → y ≠ j → y ≠ k → y ≠ i →
      Disjoint (Y y) (U.a t l) ∧ Disjoint (Y y) (U.a l j) ∧
        Disjoint (Y y) (U.a j k ∪ Dset U Y j ∪ U.b t j) ∧ Disjoint (Y y) (U.a k i) := by
    intro y ht hl hj hk hi
    refine ⟨Finset.disjoint_of_subset_left (hO.2 y)
        (Finset.disjoint_of_subset_right (a_sub U t l) (E_disj_Eij I.graph ht hl)),
      Finset.disjoint_of_subset_left (hO.2 y)
        (Finset.disjoint_of_subset_right (a_sub U l j) (E_disj_Eij I.graph hl hj)), ?_,
      Finset.disjoint_of_subset_left (hO.2 y)
        (Finset.disjoint_of_subset_right (a_sub U k i) (E_disj_Eij I.graph hk hi))⟩
    rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨Finset.disjoint_of_subset_left (hO.2 y)
        (Finset.disjoint_of_subset_right (a_sub U j k) (E_disj_Eij I.graph hj hk)),
      (Finset.disjoint_of_subset_right (sub_allocated Y y) h.hD).symm⟩,
      Finset.disjoint_of_subset_left (hO.2 y)
        (Finset.disjoint_of_subset_right (b_sub U t j) (E_disj_Eij I.graph ht hj))⟩
  intro y z hyz
  show Disjoint (c3Assign U Y i j k l t y) (c3Assign U Y i j k l t z)
  have cases : ∀ x : Fin n, (x = t ∧ c3Assign U Y i j k l t x = U.a t l) ∨
      (x = l ∧ c3Assign U Y i j k l t x = U.a l j) ∨
      (x = j ∧ c3Assign U Y i j k l t x = U.a j k ∪ Dset U Y j ∪ U.b t j) ∨
      (x = k ∧ c3Assign U Y i j k l t x = U.a k i) ∨ (x = i ∧ c3Assign U Y i j k l t x = ∅) ∨
      (x ≠ t ∧ x ≠ l ∧ x ≠ j ∧ x ≠ k ∧ x ≠ i ∧ c3Assign U Y i j k l t x = Y x) := by
    intro x
    by_cases ht : x = t
    · subst ht; exact Or.inl ⟨rfl, h.Wt⟩
    by_cases hl : x = l
    · subst hl; exact Or.inr (Or.inl ⟨rfl, h.Wl⟩)
    by_cases hj : x = j
    · subst hj; exact Or.inr (Or.inr (Or.inl ⟨rfl, h.Wj⟩))
    by_cases hk : x = k
    · subst hk; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.Wk⟩)))
    by_cases hi : x = i
    · subst hi; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.Wi⟩))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ht, hl, hj, hk, hi, h.Wo ht hl hj hk hi⟩))))
  rcases cases y with ⟨ry, ey⟩ | ⟨ry, ey⟩ | ⟨ry, ey⟩ | ⟨ry, ey⟩ | ⟨ry, ey⟩ |
      ⟨y0, y1, y2, y3, y4, ey⟩ <;>
  rcases cases z with ⟨rz, ez⟩ | ⟨rz, ez⟩ | ⟨rz, ez⟩ | ⟨rz, ez⟩ | ⟨rz, ez⟩ |
      ⟨z0, z1, z2, z3, z4, ez⟩ <;>
  rw [ey, ez] <;>
  first
  | exact absurd (ry.trans rz.symm) hyz
  | exact Finset.disjoint_empty_left _
  | exact Finset.disjoint_empty_right _
  | exact dTL | exact dTL.symm | exact dTJ | exact dTJ.symm | exact dTK | exact dTK.symm
  | exact dLJ | exact dLJ.symm | exact dLK | exact dLK.symm | exact dJK | exact dJK.symm
  | exact (dGen _ y0 y1 y2 y3 y4).1 | exact (dGen _ y0 y1 y2 y3 y4).2.1
  | exact (dGen _ y0 y1 y2 y3 y4).2.2.1 | exact (dGen _ y0 y1 y2 y3 y4).2.2.2
  | exact (dGen _ z0 z1 z2 z3 z4).1.symm | exact (dGen _ z0 z1 z2 z3 z4).2.1.symm
  | exact (dGen _ z0 z1 z2 z3 z4).2.2.1.symm | exact (dGen _ z0 z1 z2 z3 z4).2.2.2.symm
  | exact hO.1 hyz

lemma WO : IsOrientation I.graph (c3Assign U Y i j k l t) := ⟨h.Walloc, h.Wsub⟩

lemma holdW (y : Fin n) (hyi : y ≠ i) : ∀ z, z ≠ y →
    Holds I.graph (c3Assign U Y i j k l t) y z (U.a y z) ∨
      Holds I.graph (c3Assign U Y i j k l t) y z (U.b z y) ∨
      Holds I.graph (c3Assign U Y i j k l t) y z ∅ := by
  intro z hzy
  by_cases ht : y = t
  · subst ht; exact holds_single U h.hltt (Or.inl h.Wt) z hzy
  by_cases hl : y = l
  · subst hl; exact holds_single U h.hjl (Or.inl h.Wl) z hzy
  by_cases hk : y = k
  · subst hk; exact holds_single U h.hik (Or.inl h.Wk) z hzy
  by_cases hj : y = j
  · subst hj
    unfold Holds
    by_cases hzk : z = k
    · subst hzk; left; rw [h.Wj]; exact h.W_inter_jk
    rw [h.Wj, h.W_inter_j z hzk]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · unfold Holds; rw [h.Wo ht hl hj hk hyi]; exact (h.hH.1.2.1 y).1 z hzy

end C3Hyp

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m}

noncomputable def c3X (U : UnitBundles I) (Y : Alloc n m) (i j k l t : Fin n) (B : Finset (Fin m)) :
    Alloc n m :=
  Function.update (c3Assign U Y i j k l t) i B

namespace C3Hyp

variable {U : UnitBundles I} {Y : Alloc n m} {i j k l t : Fin n} (h : C3Hyp U Y i j k l t)
include h

lemma X_i (B : Finset (Fin m)) : c3X U Y i j k l t B i = B := by
  simp [c3X]

omit h in
lemma X_ne (B : Finset (Fin m)) {y : Fin n} (hy : y ≠ i) :
    c3X U Y i j k l t B y = c3Assign U Y i j k l t y := by
  simp [c3X, Function.update_of_ne hy]

lemma bki_free : FreeCandidate U (c3Assign U Y i j k l t) i (U.b k i) := by
  refine ⟨⟨k, Ne.symm h.hik, Or.inr rfl⟩, ?_⟩
  apply unalloc_of h.WO (b_sub U k i)
  · rw [h.Wk]; exact (U.disjoint k i).symm
  · rw [h.Wi]; exact Finset.disjoint_empty_right _

variable {B : Finset (Fin m)} (hB : IsChoose U (c3Assign U Y i j k l t) i B)
include hB

lemma Bfree : FreeCandidate U (c3Assign U Y i j k l t) i B := (hB.1 ⟨_, h.bki_free⟩).1
lemma Bmax : ∀ C, FreeCandidate U (c3Assign U Y i j k l t) i C → I.v i C ≤ I.v i B :=
  (hB.1 ⟨_, h.bki_free⟩).2

lemma Bsub : ∃ z0, z0 ≠ i ∧ (B = U.a i z0 ∨ B = U.b z0 i) := by
  obtain ⟨⟨z0, hz0, hf⟩, -⟩ := h.Bfree hB
  exact ⟨z0, hz0, hf⟩

lemma XO : IsOrientation I.graph (c3X U Y i j k l t B) := by
  refine ⟨isAllocation_update_free h.Walloc h.Wi (h.Bfree hB).2, ?_⟩
  intro y
  by_cases hy : y = i
  · subst hy; rw [h.X_i]
    obtain ⟨z0, -, hf⟩ := h.Bsub hB
    rcases hf with e | e <;> rw [e]
    · exact (a_sub U _ _).trans (Eij_subset_E _ _ _)
    · exact (b_sub U _ _).trans (Eij_subset_E' _ _ _)
  · rw [X_ne B hy]; exact h.Wsub y

lemma allocW_sub : allocated (c3Assign U Y i j k l t) ⊆ allocated (c3X U Y i j k l t B) := by
  intro g hg
  obtain ⟨y, hy⟩ := mem_allocated.1 hg
  have hyi : y ≠ i := by intro e; subst e; rw [h.Wi] at hy; simp at hy
  exact mem_allocated.2 ⟨y, by rw [X_ne B hyi]; exact hy⟩

lemma holdX (y : Fin n) : ∀ z, z ≠ y →
    Holds I.graph (c3X U Y i j k l t B) y z (U.a y z) ∨
      Holds I.graph (c3X U Y i j k l t B) y z (U.b z y) ∨
      Holds I.graph (c3X U Y i j k l t B) y z ∅ := by
  intro z hzy
  by_cases hy : y = i
  · subst hy
    obtain ⟨z0, hz0, hf⟩ := h.Bsub hB
    exact holds_single U hz0 (by rw [h.X_i]; exact hf) z hzy
  · unfold Holds; rw [X_ne B hy]; exact h.holdW y hy z hzy

omit hB in
lemma gen_eq {z : Fin n} (ht : z ≠ t) (hl : z ≠ l) (hj : z ≠ j) (hk : z ≠ k) (hi : z ≠ i) :
    c3X U Y i j k l t B z = Y z := by
  rw [X_ne B hi, h.Wo ht hl hj hk hi]

omit hB in

lemma res_target {y z : Fin n} (hr : Resents U Y y z) (hy : y ≠ k) (hyj : z ≠ j) :
    z ≠ t ∧ z ≠ l ∧ z ≠ j ∧ z ≠ k ∧ z ≠ i := by
  refine ⟨fun e => h.htnr ⟨y, e ▸ hr⟩, fun e => h.l_nr ⟨y, e ▸ hr⟩, hyj,
    fun e => h.k_nr ⟨y, e ▸ hr⟩, fun e => hy (h.res_i (e ▸ hr))⟩

lemma valX (y : Fin n) : ∀ C, U.IsUnit C → Disjoint C (allocated (c3X U Y i j k l t B)) →
    I.v y C ≤ I.v y (c3X U Y i j k l t B y) := by
  have hOY := h.hH.1.1
  have hUY := h.hH.1.2.1
  by_cases hyt : y = t
  · subst hyt
    intro C hC _
    rw [X_ne B (Ne.symm h.hit), h.Wt]; exact h.htmax C hC
  apply unitary2_of U _ y _ (I.mono _ _ _ (Finset.empty_subset _))
  intro z hzy C hf hd
  by_cases hyi : y = i
  · subst hyi
    rw [h.X_i]
    have hdW := Finset.disjoint_of_subset_right (h.allocW_sub hB) hd
    have hz := h.holdW z hzy y (Ne.symm hzy)
    obtain ⟨C', hC', hle⟩ := choose_cover h.WO hzy (by rw [h.Wi]; exact Finset.empty_inter _) hz hf hdW
    exact le_trans hle (h.Bmax hB C' hC')
  rw [X_ne B hyi]
  by_cases hyl : y = l
  · subst hyl; rw [h.Wl]
    by_cases hz : I.v y (U.a y z) ≤ I.v y (U.a y j)
    · exact le_trans (four_le_a U hf) hz
    push Not at hz
    have hres : Resents U Y y z := ⟨Ne.symm hzy, lt_trans h.hlj.2 hz⟩
    have hzj : z ≠ j := by intro e; subst e; exact lt_irrefl _ hz
    obtain ⟨z0, z1, z2, z3, z4⟩ := h.res_target hres (Ne.symm h.hkl) hzj
    have hXz : c3X U Y i j k y t B z = U.a z y := by
      rw [h.gen_eq z0 z1 z2 z3 z4]; exact h.hH.1.2.2.2 y z hres
    have hdz : Disjoint C (U.a z y) := by
      rw [← hXz]; exact Finset.disjoint_of_subset_right (sub_allocated _ z) hd
    exact le_trans (caseC hOY hUY hf hdz) h.hlj.2.le
  by_cases hyj : y = j
  · subst hyj; rw [h.Wj]
    exact le_trans (four_le_a U hf) (le_trans (h.vj z) h.vj'.le)
  by_cases hyk : y = k
  · subst hyk; rw [h.Wk]
    exact le_trans (four_le_a U hf) (h.hmax z)
  rw [h.Wo hyt hyl hyj hyk hyi]
  by_cases hres : Resents U Y y z
  · have hzj : z ≠ j := by intro e; subst e; exact hyl (resent_unique h.hH.1 hres h.hlj)
    obtain ⟨z0, z1, z2, z3, z4⟩ := h.res_target hres hyk hzj
    have hXz : c3X U Y i j k l t B z = U.a z y := by
      rw [h.gen_eq z0 z1 z2 z3 z4]; exact h.hH.1.2.2.2 y z hres
    have hdz : Disjoint C (U.a z y) := by
      rw [← hXz]; exact Finset.disjoint_of_subset_right (sub_allocated _ z) hd
    exact caseC hOY hUY hf hdz
  · exact le_trans (four_le_a U hf) (not_resents_val (Ne.symm hzy) hres)

lemma XU : IsUnitary U (c3X U Y i j k l t B) := fun y => ⟨h.holdX hB y, h.valX hB y⟩

lemma i_arc {z : Fin n} (hz : Resents U (c3X U Y i j k l t B) i z) :
    z = k ∨ (z ≠ t ∧ z ≠ l ∧ z ≠ j ∧ z ≠ k ∧ z ≠ i ∧ Y z = U.a z i ∧ (U.a z i).Nonempty) := by
  have hnf : ¬ Disjoint (U.a i z) (allocated (c3Assign U Y i j k l t)) := by
    intro hd
    have := h.Bmax hB (U.a i z) ⟨⟨z, Ne.symm hz.1, Or.inl rfl⟩, hd⟩
    have h2 := hz.2; rw [h.X_i] at h2
    linarith
  rw [Finset.not_disjoint_iff] at hnf
  obtain ⟨g, hga, hgal⟩ := hnf
  obtain ⟨y, hgy⟩ := mem_allocated.1 hgal
  have hgE : g ∈ I.graph.Eij i z := a_sub U i z hga
  rcases orient_mem h.WO hgE hgy with rfl | rfl
  · rw [h.Wi] at hgy; simp at hgy
  by_cases hzk : y = k
  · exact Or.inl hzk
  right
  have hgE' : g ∈ I.graph.Eij y i := by rw [Eij_comm]; exact hgE
  by_cases hzt : y = t
  · exfalso; subst hzt; rw [h.Wt] at hgy
    exact Finset.disjoint_left.1 (Eij_disj I.graph y (Ne.symm h.hil)) (a_sub U _ _ hgy) hgE'
  by_cases hzl : y = l
  · exfalso; subst hzl; rw [h.Wl] at hgy
    exact Finset.disjoint_left.1 (Eij_disj I.graph y (Ne.symm h.hij)) (a_sub U _ _ hgy) hgE'
  by_cases hzj : y = j
  · exfalso; subst hzj
    have : g ∈ c3Assign U Y i y k l t y ∩ I.graph.Eij y i := Finset.mem_inter.2 ⟨hgy, hgE'⟩
    rw [h.Wj, h.W_inter_j i h.hik] at this
    split_ifs at this
    · exact Finset.disjoint_left.1 (U.disjoint i y) hga this
    · simp at this
  have hzi : y ≠ i := hz.1.symm
  have hmem : g ∈ c3Assign U Y i j k l t y ∩ I.graph.Eij y i := Finset.mem_inter.2 ⟨hgy, hgE'⟩
  have hhold : c3Assign U Y i j k l t y ∩ I.graph.Eij y i = U.a y i := by
    rcases h.holdW y hzi i (Ne.symm hzi) with e | e | e
    · exact e
    · exfalso; have e' : c3Assign U Y i j k l t y ∩ I.graph.Eij y i = U.b i y := e
      rw [e'] at hmem; exact Finset.disjoint_left.1 (U.disjoint i y) hga hmem
    · exfalso; have e' : c3Assign U Y i j k l t y ∩ I.graph.Eij y i = ∅ := e
      rw [e'] at hmem; simp at hmem
  rw [h.Wo hzt hzl hzj hzk hzi] at hhold hmem
  have hne : (Y y ∩ I.graph.Eij y i).Nonempty := ⟨g, hmem⟩
  refine ⟨hzt, hzl, hzj, hzk, hzi, ?_, ?_⟩
  · rw [← heo_eq_inter (h.heo y hzt) hne, hhold]
  · rw [← hhold]; exact hne

lemma arcs (y z : Fin n) (hr : Resents U (c3X U Y i j k l t B) y z) :
    (Resents U Y y z ∧ y ≠ i ∧ z ≠ i) ∨ (y = i ∧ ¬ IsResented U Y z) := by
  by_cases hyi : y = i
  · subst hyi; right; refine ⟨rfl, ?_⟩
    rcases h.i_arc hB hr with rfl | ⟨-, -, -, -, -, hYz, hne⟩
    · exact h.k_nr
    · rintro ⟨w, hw⟩
      have e : U.a z w = U.a z y := by rw [← h.hH.1.2.2.2 w z hw, hYz]
      obtain ⟨g, hg⟩ := hne
      have hwy : w = y := by
        by_contra hne'
        exact Finset.disjoint_left.1 (Eij_disj I.graph z hne') (a_sub U z w (e ▸ hg)) (a_sub U z y hg)
      subst hwy
      exact h.hW.2.1 z hw
  left
  have hyk : y ≠ k := by
    rintro rfl
    have h2 := hr.2; rw [X_ne B (Ne.symm h.hik), h.Wk] at h2
    linarith [h.hmax z]
  have hr' : Resents U Y y z := by
    by_cases hyt : y = t
    · exfalso; subst hyt
      have h2 := hr.2; rw [X_ne B hyi, h.Wt] at h2
      linarith [h.htmax _ (isUnit_a hr.1)]
    by_cases hyl : y = l
    · subst hyl
      have h2 := hr.2; rw [X_ne B hyi, h.Wl] at h2
      exact ⟨hr.1, lt_trans h.hlj.2 h2⟩
    by_cases hyj : y = j
    · exfalso; subst hyj
      have h2 := hr.2; rw [X_ne B hyi, h.Wj] at h2
      linarith [h.vj z, h.vj']
    exact (resents_of_eq (h.gen_eq hyt hyl hyj hyk hyi)).1 hr
  exact ⟨hr', hyi, fun e => hyk (h.res_i (e ▸ hr'))⟩

lemma basicX (y z : Fin n) (hr : Resents U (c3X U Y i j k l t B) y z) :
    c3X U Y i j k l t B z = U.a z y := by
  rcases h.arcs hB y z hr with ⟨hr', hyi, hzi⟩ | ⟨rfl, -⟩
  · have hzj : z ≠ j := by
      intro e; subst e
      have := resent_unique h.hH.1 hr' h.hlj
      subst this
      have h2 := hr.2; rw [X_ne B hyi, h.Wl] at h2
      exact lt_irrefl _ h2
    have hyk : y ≠ k := by
      intro e; subst e
      have h2 := hr.2; rw [X_ne B hyi, h.Wk] at h2
      linarith [h.hmax z]
    obtain ⟨z0, z1, z2, z3, z4⟩ := h.res_target hr' hyk hzj
    rw [h.gen_eq z0 z1 z2 z3 z4]; exact h.hH.1.2.2.2 y z hr'
  · rcases h.i_arc hB hr with rfl | ⟨z0, z1, z2, z3, z4, hYz, -⟩
    · rw [X_ne B (Ne.symm h.hik), h.Wk]
    · rw [h.gen_eq z0 z1 z2 z3 z4, hYz]

lemma forestX : ResentForest U (c3X U Y i j k l t B) ∧ ¬ IsResented U (c3X U Y i j k l t B) i ∧
    (∀ x y z, Resents U (c3X U Y i j k l t B) x y → Resents U (c3X U Y i j k l t B) y z →
      x = i ∨ y = i ∨ z = i) :=
  forest_of h.hH i (h.arcs hB)

lemma XB : IsBasic U (c3X U Y i j k l t B) :=
  ⟨h.XO hB, h.XU hB, (h.forestX hB).1, h.basicX hB⟩

lemma k_noresent (y : Fin n) : ¬ Resents U (c3X U Y i j k l t B) k y := by
  intro hr
  have h2 := hr.2; rw [X_ne B (Ne.symm h.hik), h.Wk] at h2
  linarith [h.hmax y]

lemma j_noresent (y : Fin n) : ¬ Resents U (c3X U Y i j k l t B) j y := by
  intro hr
  have h2 := hr.2; rw [X_ne B h.hij.symm, h.Wj] at h2
  linarith [h.vj y, h.vj']

lemma l_nrX : ¬ IsResented U (c3X U Y i j k l t B) l := by
  rintro ⟨y, hy⟩
  rcases h.arcs hB y l hy with ⟨hr, -, -⟩ | ⟨rfl, -⟩
  · exact h.l_nr ⟨y, hr⟩
  · rcases h.i_arc hB hy with e | ⟨-, z1, -⟩
    · exact h.hkl e.symm
    · exact z1 rfl

lemma j_nrX : ¬ IsResented U (c3X U Y i j k l t B) j := by
  rintro ⟨y, hy⟩
  rcases h.arcs hB y j hy with ⟨hr, hyi, -⟩ | ⟨rfl, -⟩
  · have := resent_unique h.hH.1 hr h.hlj
    subst this
    have h2 := hy.2; rw [X_ne B hyi, h.Wl] at h2
    exact lt_irrefl _ h2
  · rcases h.i_arc hB hy with e | ⟨-, -, z2, -⟩
    · exact h.hkj e.symm
    · exact z2 rfl

omit hB in
lemma i_notin : i ∉ ({l, j, k} : Finset (Fin n)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h.hil, h.hij, h.hik⟩

omit hB in
lemma erase_eq : ({l, j, k} : Finset (Fin n)).erase k = {l, j} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hx⟩; rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr hx
    · exact absurd hx hne
  · rintro (rfl | rfl)
    · exact ⟨h.hkl.symm, Or.inl rfl⟩
    · exact ⟨h.hkj.symm, Or.inr (Or.inl rfl)⟩

lemma h1g : ∀ r, r ∉ ({l, j, k} : Finset (Fin n)) →
    (({l, j, k} : Finset (Fin n)).erase k).Nonempty →
    ∃ i0 ∈ ({l, j, k} : Finset (Fin n)).erase k,
      (∀ l' ∈ ({l, j, k} : Finset (Fin n)).erase k, I.v r (U.a r l') ≤ I.v r (U.a r i0)) ∧
      (Disjoint (c3X U Y i j k l t B i0) (U.a i0 r) ∨
        Disjoint (c3X U Y i j k l t B i0) (U.a r i0)) := by
  intro r hr _
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  obtain ⟨hrl, hrj, hrk⟩ := hr
  rw [h.erase_eq]
  by_cases hv : I.v r (U.a r j) ≤ I.v r (U.a r l)
  · refine ⟨l, by simp, ?_, Or.inl ?_⟩
    · intro l' hl'; simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
      rcases hl' with rfl | rfl
      · exact le_refl _
      · exact hv
    · rw [X_ne B h.hil.symm, h.Wl]
      exact Finset.disjoint_of_subset_left (a_sub U l j)
        (Finset.disjoint_of_subset_right (a_sub U l r) (Eij_disj I.graph l (Ne.symm hrj)))
  · push Not at hv
    refine ⟨j, by simp, ?_, Or.inr ?_⟩
    · intro l' hl'; simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
      rcases hl' with rfl | rfl
      · exact hv.le
      · exact le_refl _
    · rw [X_ne B h.hij.symm, h.Wj]
      have harj : U.a r j ⊆ I.graph.Eij j r := by rw [Eij_comm]; exact a_sub U r j
      rw [Finset.disjoint_left]; intro g hgW hga
      have hmem : g ∈ (U.a j k ∪ Dset U Y j ∪ U.b t j) ∩ I.graph.Eij j r :=
        Finset.mem_inter.2 ⟨hgW, harj hga⟩
      rw [h.W_inter_j r hrk] at hmem
      split_ifs at hmem
      · exact Finset.disjoint_left.1 (U.disjoint r j) hga hmem
      · simp at hmem

lemma h4 : ∀ x, x ∉ ({l, j, k} : Finset (Fin n)) → HoldsExactlyOneUnit U (c3X U Y i j k l t B) x := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨hxl, hxj, hxk⟩ := hx
  by_cases hxi : x = i
  · subst hxi
    obtain ⟨z0, hz0, hf⟩ := h.Bsub hB
    exact ⟨z0, hz0, by rw [h.X_i]; exact hf⟩
  by_cases hxt : x = t
  · subst hxt
    exact ⟨l, h.hltt, Or.inl (by rw [X_ne B hxi, h.Wt])⟩
  · exact (heo_congr (h.gen_eq hxt hxl hxj hxk hxi)).2 (h.heo x hxt)

end C3Hyp

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m}

theorem c3_hyp (hI : I.Cancelable) {U : UnitBundles I} {X : Alloc n m} {s t r p q : Fin n}
    (hinv : D1Inv U X s t) (hsr : Resents U X s r) (hps : p ≠ s) (hpt : p ≠ t) (hqs : q ≠ s)
    (hqt : q ≠ t) (hpq : p ≠ q) (hW : WeakMostResents U X p q)
    (hlt : I.v r (X r) < I.v r (U.a r p ∪ Dset U X r ∪ U.b t r)) : C3Hyp U X q r p s t := by
  have hH := hinv.hH
  have hD := ((observation_3_2 I hI U X hH.1).2 r ⟨s, hsr⟩
    (fun k hk => resenter_not_resented hH hk) (fun y => hH.2 s r y hsr)).2
  exact ⟨hH, hW, Ne.symm hpq, hsr, hps, hpt, hqt, hqs, hinv.hsp.1, hinv.hsp.2.2.1, hinv.tmax,
    hlt, hinv.heo, hD⟩

namespace C3Hyp

variable {U : UnitBundles I} {Y : Alloc n m} {i j k l t : Fin n} (h : C3Hyp U Y i j k l t)
include h

lemma hk_mem : k ∈ ({l, j, k} : Finset (Fin n)) := by simp

variable {B : Finset (Fin m)} (hB : IsChoose U (c3Assign U Y i j k l t) i B)
include hB

lemma rt_bound (hI : I.Cancelable) :
    ∀ len Xs roots, ReduceTreesPrefix U (c3X U Y i j k l t B) i len Xs roots → len ≤ n :=
  (lemma_4_3g I hI U _ (h.XB hB) {l, j, k} i h.i_notin k h.hk_mem (h.h1g hB)
    ⟨Or.inl (by rw [X_ne B (Ne.symm h.hik), h.Wk]), h.k_noresent hB⟩ (h.forestX hB).2.1
    (h.h4 hB)).2.1

lemma rt_progress (hI : I.Cancelable) :
    ∀ len Xs roots, ReduceTreesPrefix U (c3X U Y i j k l t B) i len Xs roots →
      TreeHeightGtOne U (Xs len) (roots len) → ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j :=
  fun len Xs roots hpre hH =>
    reduceTrees_progress_43g I hI U _ (h.XB hB) {l, j, k} i h.i_notin k h.hk_mem (h.h1g hB)
      ⟨Or.inl (by rw [X_ne B (Ne.symm h.hik), h.Wk]), h.k_noresent hB⟩ (h.forestX hB).2.1
      (h.h4 hB) len Xs roots hpre hH

theorem post (hI : I.Cancelable) (Xs : Alloc n m) (len : ℕ)
    (hrun : ReduceTreesRun U (c3X U Y i j k l t B) i Xs len) :
    D1Inv U Xs l j ∧ rsCard U Xs l < rsCard U Y l := by
  have hXk : c3X U Y i j k l t B k = U.a k i := by rw [X_ne B (Ne.symm h.hik), h.Wk]
  have hXl : c3X U Y i j k l t B l = U.a l j := by rw [X_ne B h.hil.symm, h.Wl]
  obtain ⟨hHs, hsame, hnr, -, hins⟩ :=
    lemma_4_6g I hI U _ (h.XB hB) {l, j, k} i h.i_notin k h.hk_mem (h.h1g hB)
      ⟨hXk, h.k_noresent hB⟩ ⟨(h.forestX hB).2.1, (h.forestX hB).2.2⟩ (h.h4 hB) Xs len hrun
  have h43 := (lemma_4_3g I hI U _ (h.XB hB) {l, j, k} i h.i_notin k h.hk_mem (h.h1g hB)
    ⟨Or.inl hXk, h.k_noresent hB⟩ (h.forestX hB).2.1 (h.h4 hB)).2.2 Xs len hrun
  have hsl : Xs l = U.a l j := by rw [hsame l (by simp), hXl]
  have hsk : Xs k = U.a k i := by rw [hsame k (by simp), hXk]
  have hsj : Xs j = c3X U Y i j k l t B j := hsame j (by simp)
  refine ⟨⟨hHs, ⟨Ne.symm h.hjl, hnr l (by simp) h.hkl.symm (h.l_nrX hB),
    hnr j (by simp) h.hkj.symm (h.j_nrX hB), Or.inl hsl⟩, ?_, ?_, ?_,
    ⟨i, k, h.hil, h.hij, h.hkl, h.hkj, h.hik, hins, ?_, hsk, h.vi⟩⟩, ?_⟩
  · intro x hxj
    by_cases hxl : x = l
    · subst hxl; exact ⟨j, h.hjl, Or.inl hsl⟩
    by_cases hxk : x = k
    · subst hxk; exact ⟨i, h.hik, Or.inl hsk⟩
    exact h43.2.1 x (by simp [hxl, hxj, hxk])
  · intro y; rw [resents_of_eq hsj]; exact h.j_noresent hB y
  · apply unit_le U j _ _ (I.mono _ _ _ (Finset.empty_subset _))
    intro y _; rw [← h.Yj]; exact h.vj y
  · intro w hr; have h2 := hr.2; rw [hsk] at h2; linarith [h.hmax w]
  · have hsl' : Xs l = c3X U Y i j k l t B l := by rw [hsl, hXl]
    refine rsCard_lt ?_ h.hlj ?_
    · intro z hr
      rcases h.arcs hB l z ((resents_of_eq hsl').1 hr) with ⟨hr', -, -⟩ | ⟨e, -⟩
      · exact hr'
      · exact absurd e.symm h.hil
    · intro hr; have h2 := hr.2; rw [hsl] at h2; exact lt_irrefl _ h2

end C3Hyp

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ}

section Raw

variable (Γ : Multigraph n m) (a b : Fin n → Fin n → Finset (Fin m))

def resW (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (u z : Fin n) : Prop :=
  u ≠ z ∧ w u (X u) < w u (a u z)

def wmrW (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (p q : Fin n) : Prop :=
  (¬ ∃ y, resW a w X y p) ∧ (∀ z, ¬ resW a w X q z) ∧ X q = a q p ∧
    ∀ z, w p (a p z) ≤ w p (a p q)

noncomputable def DsetV (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (j : Fin n) :
    Finset (Fin m) :=
  (Finset.univ.filter fun x => ∃ u, resW a w X u x).biUnion fun x => b x j

noncomputable def BsetR (t : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun j => j ≠ t).biUnion fun j => b j t

noncomputable def W2R (t p : Fin n) : Finset (Fin m) := a t p ∪ (BsetR b t \ Γ.Eij t p)

noncomputable def W3R (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (t r p : Fin n) :
    Finset (Fin m) := a r p ∪ DsetV a b w X r ∪ b t r

def L1 (X : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun u => (u, X u)) ++
    ((List.finRange n) ×ˢ (List.finRange n)).map (fun p => (p.1, a p.1 p.2))

noncomputable def L2 (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (s t : Fin n) :
    List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun q => (q, b q s ∪ AsetR Γ a X q)) ++
    (List.finRange n).map (fun p => (t, W2R Γ a b t p)) ++
    ((List.finRange n) ×ˢ (List.finRange n)).map (fun rp => (rp.1, W3R a b w X t rp.1 rp.2))

lemma L1_length (X : Alloc n m) : (L1 a X).length = n + n * n := by
  simp [L1, List.length_product]

lemma L2_length (w : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (s t : Fin n) :
    (L2 Γ a b w X s t).length = n + n + n * n := by
  simp [L2, List.length_product]; omega

def c1w (w1 w2 : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (s q : Fin n) : Prop :=
  resW a w1 X s q ∧ w1 q (X q) < w2 q (b q s ∪ AsetR Γ a X q)

def c2w (w1 w2 : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (s t p q : Fin n) : Prop :=
  p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t ∧ p ≠ q ∧ wmrW a w1 X p q ∧ w1 t (X t) < w2 t (W2R Γ a b t p)

def c3w (w1 w2 : Fin n → Finset (Fin m) → ℝ) (X : Alloc n m) (s t r p q : Fin n) : Prop :=
  resW a w1 X s r ∧ p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t ∧ p ≠ q ∧ wmrW a w1 X p q ∧
    w1 r (X r) < w2 r (W3R a b w1 X t r p)

noncomputable def c1R (X : Alloc n m) (s t q : Fin n) : Alloc n m :=
  Function.update (updateU1R Γ a b X s q) t (a t s)

noncomputable def u2R (X : Alloc n m) (t p q : Fin n) : Alloc n m :=
  fun j =>
    if j = t then a t p ∪ (BsetR b t \ Γ.Eij t p)
    else if j = p then a p q
    else if j = q then ∅
    else if X j ⊆ Γ.Eij j t then a j t
    else X j

noncomputable def c3R (w : Fin n → Finset (Fin m) → ℝ) (Y : Alloc n m) (i j k l t : Fin n) :
    Alloc n m :=
  fun y => if y = t then a t l else if y = l then a l j
    else if y = j then a j k ∪ DsetV a b w Y j ∪ b t j
    else if y = k then a k i else if y = i then ∅ else Y y

noncomputable def stepD1
    (C : Multigraph n m → (Fin n → Fin n → Finset (Fin m)) → (Fin n → Fin n → Finset (Fin m)) →
      Alloc n m → Fin n → OracleProg n m (Finset (Fin m)))
    (RT : Multigraph n m → (Fin n → Fin n → Finset (Fin m)) → (Fin n → Fin n → Finset (Fin m)) →
      Alloc n m → Fin n → OracleProg n m (Alloc n m))
    (s : Fin n) (st : Alloc n m × Fin n) : OracleProg n m (Option (Alloc n m × Fin n)) :=
  OracleProg.bind (OracleProg.ask (L1 a st.1)) fun w1 =>
  OracleProg.bind (OracleProg.ask (L2 Γ a b w1 st.1 s st.2)) fun w2 =>
  if h1 : ∃ q, c1w Γ a b w1 w2 st.1 s q then
    OracleProg.ret (some (c1R Γ a b st.1 s st.2 (Classical.choose h1), Classical.choose h1))
  else if h2 : ∃ pq : Fin n × Fin n, c2w Γ a b w1 w2 st.1 s st.2 pq.1 pq.2 then
    OracleProg.bind (C Γ a b (u2R Γ a b st.1 st.2 (Classical.choose h2).1 (Classical.choose h2).2)
        (Classical.choose h2).2) fun B =>
      OracleProg.bind (RT Γ a b (Function.update
          (u2R Γ a b st.1 st.2 (Classical.choose h2).1 (Classical.choose h2).2)
          (Classical.choose h2).2 B) (Classical.choose h2).2) fun Z =>
        OracleProg.ret (some (Z, st.2))
  else if h3 : ∃ x : Fin n × Fin n × Fin n, c3w a b w1 w2 st.1 s st.2 x.1 x.2.1 x.2.2 then
    OracleProg.bind (C Γ a b (c3R a b w1 st.1 (Classical.choose h3).2.2 (Classical.choose h3).1
        (Classical.choose h3).2.1 s st.2) (Classical.choose h3).2.2) fun B =>
      OracleProg.bind (RT Γ a b (Function.update (c3R a b w1 st.1 (Classical.choose h3).2.2
          (Classical.choose h3).1 (Classical.choose h3).2.1 s st.2) (Classical.choose h3).2.2 B)
          (Classical.choose h3).2.2) fun Z =>
        OracleProg.ret (some (Z, (Classical.choose h3).1))
  else OracleProg.ret none

end Raw

section Agree

variable {I : MultigraphInstance n m} (U : UnitBundles I)

def C1c (X : Alloc n m) (s q : Fin n) : Prop :=
  Resents U X s q ∧ I.v q (X q) < I.v q (U.b q s ∪ Aset U X q)

def C2c (X : Alloc n m) (s t p q : Fin n) : Prop :=
  p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t ∧ p ≠ q ∧ WeakMostResents U X p q ∧
    I.v t (X t) < I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p))

def C3c (X : Alloc n m) (s t r p q : Fin n) : Prop :=
  Resents U X s r ∧ p ≠ s ∧ p ≠ t ∧ q ≠ s ∧ q ≠ t ∧ p ≠ q ∧ WeakMostResents U X p q ∧
    I.v r (X r) < I.v r (U.a r p ∪ Dset U X r ∪ U.b t r)

lemma w1_X (X : Alloc n m) (u : Fin n) :
    OracleProg.restrictTo (L1 U.a X) I.v u (X u) = I.v u (X u) :=
  OracleProg.restrictTo_of_mem (by simp [L1])

lemma w1_a (X : Alloc n m) (u z : Fin n) :
    OracleProg.restrictTo (L1 U.a X) I.v u (U.a u z) = I.v u (U.a u z) := by
  apply OracleProg.restrictTo_of_mem
  simp only [L1, List.mem_append, List.mem_map]
  right; exact ⟨(u, z), by simp, rfl⟩

lemma resW_eq (X : Alloc n m) : resW U.a (OracleProg.restrictTo (L1 U.a X) I.v) X = Resents U X := by
  funext u z
  simp only [resW, Resents, w1_X, w1_a]

lemma wmrW_iff (X : Alloc n m) (p q : Fin n) :
    wmrW U.a (OracleProg.restrictTo (L1 U.a X) I.v) X p q ↔ WeakMostResents U X p q := by
  unfold wmrW WeakMostResents IsResented
  rw [resW_eq]
  simp only [w1_a]

lemma DsetV_eq (X : Alloc n m) (j : Fin n) :
    DsetV U.a U.b (OracleProg.restrictTo (L1 U.a X) I.v) X j = Dset U X j := by
  unfold DsetV Dset resentedSet IsResented
  rw [resW_eq]
  ext g; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

lemma W3R_eq (X : Alloc n m) (t r p : Fin n) :
    W3R U.a U.b (OracleProg.restrictTo (L1 U.a X) I.v) X t r p = U.a r p ∪ Dset U X r ∪ U.b t r := by
  unfold W3R; rw [DsetV_eq]

lemma c3R_eq (X : Alloc n m) (i j k l t : Fin n) :
    c3R U.a U.b (OracleProg.restrictTo (L1 U.a X) I.v) X i j k l t = c3Assign U X i j k l t := by
  unfold c3R c3Assign; rw [DsetV_eq]

lemma u2R_eq (X : Alloc n m) (t p q : Fin n) : u2R I.graph U.a U.b X t p q = u2Assign U X t p q := rfl

lemma c1R_eq (X : Alloc n m) (s t q : Fin n) : c1R I.graph U.a U.b X s t q = c1Alloc U X s t q := rfl

variable (X : Alloc n m) (s t : Fin n)

noncomputable abbrev w1T : Fin n → Finset (Fin m) → ℝ := OracleProg.restrictTo (L1 U.a X) I.v
noncomputable abbrev w2T : Fin n → Finset (Fin m) → ℝ :=
  OracleProg.restrictTo (L2 I.graph U.a U.b (w1T U X) X s t) I.v

lemma c1w_iff (q : Fin n) :
    c1w I.graph U.a U.b (w1T U X) (w2T U X s t) X s q ↔ C1c U X s q := by
  unfold c1w C1c w1T w2T
  rw [resW_eq, w1_X]
  have : OracleProg.restrictTo (L2 I.graph U.a U.b (w1T U X) X s t) I.v q
      (U.b q s ∪ AsetR I.graph U.a X q) = I.v q (U.b q s ∪ Aset U X q) := by
    rw [OracleProg.restrictTo_of_mem (by simp [L2])]; rfl
  rw [this]

lemma c2w_iff (p q : Fin n) :
    c2w I.graph U.a U.b (w1T U X) (w2T U X s t) X s t p q ↔ C2c U X s t p q := by
  unfold c2w C2c w1T w2T
  rw [wmrW_iff, w1_X]
  have hm : (t, W2R I.graph U.a U.b t p) ∈ L2 I.graph U.a U.b (w1T U X) X s t := by
    simp only [L2, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨p, List.mem_finRange p, rfl⟩)
  have : OracleProg.restrictTo (L2 I.graph U.a U.b (w1T U X) X s t) I.v t
      (W2R I.graph U.a U.b t p) = I.v t (U.a t p ∪ (Bset U t \ I.graph.Eij t p)) := by
    rw [OracleProg.restrictTo_of_mem hm]; rfl
  rw [this]

lemma c3w_iff (r p q : Fin n) :
    c3w U.a U.b (w1T U X) (w2T U X s t) X s t r p q ↔ C3c U X s t r p q := by
  unfold c3w C3c w1T w2T
  rw [wmrW_iff, w1_X, resW_eq]
  have hm : (r, W3R U.a U.b (w1T U X) X t r p) ∈ L2 I.graph U.a U.b (w1T U X) X s t := by
    simp only [L2, List.mem_append, List.mem_map]
    exact Or.inr ⟨(r, p), by simp, rfl⟩
  have : OracleProg.restrictTo (L2 I.graph U.a U.b (w1T U X) X s t) I.v r
      (W3R U.a U.b (w1T U X) X t r p) = I.v r (U.a r p ∪ Dset U X r ∪ U.b t r) := by
    rw [OracleProg.restrictTo_of_mem hm, W3R_eq]
  rw [this]

end Agree

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I)

noncomputable def muD1 (s : Fin n) (st : Alloc n m × Fin n) : ℕ :=
  (n + 1) * rsCard U st.1 s + phiC2 U st.1 st.2

def DoneD1 (s : Fin n) (st : Alloc n m × Fin n) : Prop :=
  (¬ ∃ q, C1c U st.1 s q) ∧ (¬ ∃ p q, C2c U st.1 s st.2 p q) ∧
    (¬ ∃ r p q, C3c U st.1 s st.2 r p q)

lemma muD1_le (s : Fin n) (st : Alloc n m × Fin n) : muD1 U s st ≤ (n + 1) * n + n := by
  unfold muD1
  have h1 := rsCard_le_n (U := U) st.1 s
  have h2 := phiC2_le_n (U := U) st.1 st.2
  nlinarith

variable {U}

lemma mu_lt_of_rs {s : Fin n} {st st' : Alloc n m × Fin n}
    (h : rsCard U st'.1 s < rsCard U st.1 s) : muD1 U s st' < muD1 U s st := by
  unfold muD1
  have h2 := phiC2_le_n (U := U) st'.1 st'.2
  nlinarith

lemma mu_lt_of_phi {s : Fin n} {st st' : Alloc n m × Fin n}
    (h1 : rsCard U st'.1 s ≤ rsCard U st.1 s) (h2 : phiC2 U st'.1 st'.2 < phiC2 U st.1 st.2) :
    muD1 U s st' < muD1 U s st := by
  unfold muD1; nlinarith

section Step

variable (hI : I.Cancelable)
  {C : Multigraph n m → (Fin n → Fin n → Finset (Fin m)) → (Fin n → Fin n → Finset (Fin m)) →
      Alloc n m → Fin n → OracleProg n m (Finset (Fin m))}
  {RT : Multigraph n m → (Fin n → Fin n → Finset (Fin m)) → (Fin n → Fin n → Finset (Fin m)) →
      Alloc n m → Fin n → OracleProg n m (Alloc n m)}
  {cC cR : ℕ}
  (hC : ∀ X i, IsChoose U X i ((C I.graph U.a U.b X i).eval I.v) ∧
    (C I.graph U.a U.b X i).queries I.v ≤ cC)
  (hRT : ∀ X h0, (∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots → len ≤ n) →
    (∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots →
      TreeHeightGtOne U (Xs len) (roots len) → ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) →
    (∃ len, ReduceTreesRun U X h0 ((RT I.graph U.a U.b X h0).eval I.v) len) ∧
      (RT I.graph U.a U.b X h0).queries I.v ≤ cR)
include hI hC hRT

lemma c2_branch {X : Alloc n m} {s t p q : Fin n} (hinv : D1Inv U X s t) (hc : C2c U X s t p q) :
    let B := (C I.graph U.a U.b (u2R I.graph U.a U.b X t p q) q).eval I.v
    let Z := (RT I.graph U.a U.b (Function.update (u2R I.graph U.a U.b X t p q) q B) q).eval I.v
    D1Inv U Z s t ∧ muD1 U s (Z, t) < muD1 U s (X, t) ∧
      (C I.graph U.a U.b (u2R I.graph U.a U.b X t p q) q).queries I.v ≤ cC ∧
      (RT I.graph U.a U.b (Function.update (u2R I.graph U.a U.b X t p q) q B) q).queries I.v ≤ cR := by
  intro B Z
  obtain ⟨hps, hpt, hqs, hqt, hpq, hW, hlt⟩ := hc
  have hpre := c2_pre hinv hps hpt hqs hqt hpq hW hlt
  obtain ⟨hB, hBq⟩ := hC (u2Assign U X t p q) q
  obtain ⟨hbd, hpr, -⟩ := S7.u2_full U hI hpre hB
  obtain ⟨⟨len, hrun⟩, hRq⟩ := hRT _ q hbd hpr
  obtain ⟨h1, h2, h3⟩ := c2_step hI hinv hpre hB hrun
  exact ⟨h1, mu_lt_of_phi h2 h3, hBq, hRq⟩

lemma c3_branch {X : Alloc n m} {s t r p q : Fin n} (hinv : D1Inv U X s t)
    (hc : C3c U X s t r p q) :
    let B := (C I.graph U.a U.b (c3Assign U X q r p s t) q).eval I.v
    let Z := (RT I.graph U.a U.b (Function.update (c3Assign U X q r p s t) q B) q).eval I.v
    D1Inv U Z s r ∧ muD1 U s (Z, r) < muD1 U s (X, t) ∧
      (C I.graph U.a U.b (c3Assign U X q r p s t) q).queries I.v ≤ cC ∧
      (RT I.graph U.a U.b (Function.update (c3Assign U X q r p s t) q B) q).queries I.v ≤ cR := by
  intro B Z
  obtain ⟨hsr, hps, hpt, hqs, hqt, hpq, hW, hlt⟩ := hc
  have h := c3_hyp hI hinv hsr hps hpt hqs hqt hpq hW hlt
  obtain ⟨hB, hBq⟩ := hC (c3Assign U X q r p s t) q
  obtain ⟨⟨len, hrun⟩, hRq⟩ := hRT _ q (h.rt_bound hB hI) (h.rt_progress hB hI)
  obtain ⟨h1, h2⟩ := h.post hB hI Z len hrun
  exact ⟨h1, mu_lt_of_rs h2, hBq, hRq⟩

theorem step_spec (s : Fin n) (st : Alloc n m × Fin n) (hinv : D1Inv U st.1 s st.2) :
    (∀ st', (stepD1 I.graph U.a U.b C RT s st).eval I.v = some st' →
      D1Inv U st'.1 s st'.2 ∧ muD1 U s st' < muD1 U s st) ∧
    ((stepD1 I.graph U.a U.b C RT s st).eval I.v = none → DoneD1 U s st) ∧
    (stepD1 I.graph U.a U.b C RT s st).queries I.v ≤ (n + n * n) + (n + n + n * n) + cC + cR := by
  obtain ⟨X, t⟩ := st
  simp only at hinv
  refine ⟨fun st' hs => ?_, fun hs => ?_, ?_⟩
  · simp only [stepD1, OracleProg.eval_bind, OracleProg.eval_ask] at hs
    split_ifs at hs with h1 h2 h3
    · simp only [OracleProg.eval_ret, Option.some.injEq] at hs
      subst hs
      have hq := (c1w_iff U X s t _).1 (Classical.choose_spec h1)
      obtain ⟨h1', h2'⟩ := c1_step hI hinv hq.1 hq.2
      exact ⟨h1', mu_lt_of_rs h2'⟩
    · simp only [OracleProg.eval_bind, OracleProg.eval_ret, Option.some.injEq] at hs
      subst hs
      have hc := (c2w_iff U X s t _ _).1 (Classical.choose_spec h2)
      obtain ⟨h1', h2', -⟩ := c2_branch hI hC hRT hinv hc
      exact ⟨h1', h2'⟩
    · simp only [OracleProg.eval_bind, OracleProg.eval_ret, Option.some.injEq] at hs
      subst hs
      have hc := (c3w_iff U X s t _ _ _).1 (Classical.choose_spec h3)
      have e := c3R_eq U X (Classical.choose h3).2.2 (Classical.choose h3).1
        (Classical.choose h3).2.1 s t
      rw [e]
      obtain ⟨h1', h2', -⟩ := c3_branch hI hC hRT hinv hc
      exact ⟨h1', h2'⟩
    · simp at hs
  · simp only [stepD1, OracleProg.eval_bind, OracleProg.eval_ask] at hs
    split_ifs at hs with h1 h2 h3
    · simp at hs
    · simp [OracleProg.eval_bind] at hs
    · simp [OracleProg.eval_bind] at hs
    · refine ⟨fun ⟨q, hq⟩ => h1 ⟨q, (c1w_iff U X s t q).2 hq⟩,
        fun ⟨p, q, hq⟩ => h2 ⟨(p, q), (c2w_iff U X s t p q).2 hq⟩,
        fun ⟨r, p, q, hq⟩ => h3 ⟨(r, p, q), (c3w_iff U X s t r p q).2 hq⟩⟩
  · simp only [stepD1, OracleProg.queries_bind, OracleProg.queries_ask, OracleProg.eval_ask,
      OracleProg.eval_bind, L1_length, L2_length]
    split_ifs with h1 h2 h3
    · simp only [OracleProg.queries_ret]; omega
    · have hc := (c2w_iff U X s t _ _).1 (Classical.choose_spec h2)
      obtain ⟨-, -, hq1, hq2⟩ := c2_branch hI hC hRT hinv hc
      simp only [OracleProg.queries_bind, OracleProg.queries_ret]
      omega
    · have hc := (c3w_iff U X s t _ _ _).1 (Classical.choose_spec h3)
      have e := c3R_eq U X (Classical.choose h3).2.2 (Classical.choose h3).1
        (Classical.choose h3).2.1 s t
      obtain ⟨-, -, hq1, hq2⟩ := c3_branch hI hC hRT hinv hc
      simp only [OracleProg.queries_bind, OracleProg.queries_ret, e]
      omega
    · simp only [OracleProg.queries_ret]; omega

end Step

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

lemma c0_pre {n m : ℕ} {I : MultigraphInstance n m} (hI : I.Cancelable) {U : UnitBundles I}
    {Y : Alloc n m} {s t p q : Fin n} (hsp : IsSupportPair U Y s t) (hps : p ≠ s) (hpt : p ≠ t)
    (hU : U1Applicable U Y p q) :
    IsHeightOne U (updateU1 U Y p q) ∧ ∃ s₁ t₁ s₂ t₂ : Fin n,
      IsSupportPair U (updateU1 U Y p q) s₁ t₁ ∧ IsSupportPair U (updateU1 U Y p q) s₂ t₂ ∧
        s₁ ≠ s₂ ∧ s₁ ≠ t₂ ∧ t₁ ≠ s₂ ∧ t₁ ≠ t₂ := by
  obtain ⟨hsp2, -, hsub, hH', -⟩ := lemma_5_6 I hI U Y p q hU
  have hqs : q ≠ s := fun e => hsp.2.1 ⟨p, e ▸ hU.2.1⟩
  have hqt : q ≠ t := fun e => hsp.2.2.1 ⟨p, e ▸ hU.2.1⟩
  have hsp1 : IsSupportPair U (updateU1 U Y p q) s t := by
    refine ⟨hsp.1, fun ⟨u, hu⟩ => hsp.2.1 ⟨u, hsub u s hu⟩,
      fun ⟨u, hu⟩ => hsp.2.2.1 ⟨u, hsub u t hu⟩, ?_⟩
    rw [U1W.upd_o Y (Ne.symm hps) (Ne.symm hqs)]
    exact hsp.2.2.2
  exact ⟨hH', s, t, p, q, hsp1, hsp2, Ne.symm hps, Ne.symm hqs, Ne.symm hpt, Ne.symm hqt⟩

theorem c0_route : PolyTimeEFXFrom fun n m I U Y => ∃ s t p q : Fin n,
    IsSupportPair U Y s t ∧ p ≠ s ∧ p ≠ t ∧ U1Applicable U Y p q := by
  obtain ⟨A, pp, hA⟩ := lemma_5_7
  have h4 : PolyTimeEFXFrom4 (fun n m I U Y s t p q =>
      IsSupportPair U Y s t ∧ p ≠ s ∧ p ≠ t ∧ U1Applicable U Y p q) :=
    ⟨fun n m Γ a b Y _ _ p q => A n m Γ a b (updateU1R Γ a b Y p q), pp,
      fun n m I U Y s t p q hI hP => hA n m I U _ hI (c0_pre hI hP.1 hP.2.1 hP.2.2.1 hP.2.2.2)⟩
  exact PolyTimeEFXFrom4.exists h4

theorem final_stage : PolyTimeEFXFrom fun n m I U Y =>
    ∃ s t : Fin n, D1Inv U Y s t ∧ DoneD1 U s (Y, t) := by
  refine PolyTimeEFXFrom.mono
    (PolyTimeEFXFrom.or (PolyTimeEFXFrom.or c0_route lemma_6_1) lemma_D_1_dump) ?_
  intro n m I U Y hI ⟨s, t, hinv, hd⟩
  by_cases h61 : ∃ k i l j : Fin n, [k, i, l, j].Nodup ∧ Resents U Y k i ∧ Resents U Y l j ∧
      I.v j (Y j) < I.v j (Dset U Y j ∪ U.a j k) ∧ I.v i (Y i) < I.v i (Dset U Y i ∪ U.a i l)
  · exact Or.inl (Or.inr ⟨hinv.hH, h61⟩)
  by_cases hC0 : ∃ p q : Fin n, p ≠ s ∧ p ≠ t ∧ U1Applicable U Y p q
  · obtain ⟨p, q, hps, hpt, hU⟩ := hC0
    exact Or.inl (Or.inl ⟨s, t, p, q, hinv.hsp, hps, hpt, hU⟩)
  refine Or.inr ⟨hinv.hH, s, t, hinv.hsp, hinv.heo, hinv.tnr, hinv.tmax, hinv.wit, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    by_contra hc
    push Not at hc
    by_cases hp : p = s
    · rw [hp] at hpq hc
      exact hd.1 ⟨q, hpq, hc⟩
    by_cases hpt : p = t
    · rw [hpt] at hpq
      exact hinv.tnr q hpq
    exact hC0 ⟨p, q, hp, hpt, hinv.hH, hpq, hinv.hH.1.2.2.2 p q hpq, by
      rw [hinv.hH.1.2.2.2 p q hpq] at hc ⊢; exact hc⟩
  · intro p q hps hpt hqs hqt hpq hW
    by_contra hc
    push Not at hc
    exact hd.2.1 ⟨p, q, hps, hpt, hqs, hqt, hpq, hW, hc⟩
  · intro r p q hsr hps hpt hqs hqt hpq hW
    by_contra hc
    push Not at hc
    exact hd.2.2 ⟨r, p, q, hsr, hps, hpt, hqs, hqt, hpq, hW, hc⟩
  · intro k i l j hnd hki hlj hj
    by_contra hc
    push Not at hc
    exact h61 ⟨k, i, l, j, hnd, hki, hlj, hj, hc⟩

lemma chain_bound {n m : ℕ} {I : MultigraphInstance n m} (U : UnitBundles I) (s : Fin n)
    (f : ℕ → Alloc n m × Fin n) (len : ℕ)
    (hR : ∀ i < len, muD1 U s (f (i + 1)) < muD1 U s (f i)) : len < (n + 1) * n + n + 1 := by
  have key : ∀ i ≤ len, muD1 U s (f i) + i ≤ muD1 U s (f 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hR k (by omega)
      have h2 := ih (by omega)
      omega
  have h1 := key len le_rfl
  have h2 := muD1_le U s (f 0)
  omega

theorem main_route : PolyTimeEFXFrom fun n m I U X => ∃ s t : Fin n, D1Inv U X s t := by
  obtain ⟨C, pC, hC⟩ := choose_poly
  obtain ⟨RT, pR, hRT⟩ := reduceTrees_poly
  obtain ⟨F, pF, hF⟩ := final_stage
  have h4 : PolyTimeEFXFrom4 (fun n m I U X s t _ _ => D1Inv U X s t) := by
    refine ⟨fun n m Γ a b X s t _ _ => OracleProg.bind
      (OracleProg.loop (stepD1 Γ a b (C n m) (RT n m) s) ((n + 1) * n + n + 1) (X, t))
      (fun st => F n m Γ a b st.1),
      (Polynomial.X + 1) ^ 2 * (Polynomial.X + Polynomial.X + Polynomial.X + Polynomial.X ^ 2 +
        Polynomial.X ^ 2 + pC + pR) + pF, ?_⟩
    intro n m I U X s t _ _ hI hinv
    have hstep := step_spec (U := U) hI (C := C n m) (RT := RT n m) (cC := pC.eval (n + m))
      (cR := pR.eval (n + m)) (fun X i => hC n m I U X i)
      (fun X h0 h1 h2 => hRT n m I U X h0 h1 h2) s
    have hl := OracleProg.loop_spec I.v (stepD1 I.graph U.a U.b (C n m) (RT n m) s)
      (fun st => D1Inv U st.1 s st.2) (DoneD1 U s) (fun st st' => muD1 U s st' < muD1 U s st)
      ((n + n * n) + (n + n + n * n) + pC.eval (n + m) + pR.eval (n + m))
      (fun st hi st' he => ⟨((hstep st hi).1 st' he).2, ((hstep st hi).1 st' he).1⟩)
      (fun st hi he => (hstep st hi).2.1 he)
      (fun st hi => (hstep st hi).2.2)
      ((n + 1) * n + n + 1) (X, t) hinv
      (fun f len _ hR => chain_bound U s f len hR)
    obtain ⟨hI', hD', -, hq⟩ := hl
    obtain ⟨hFe, hFq⟩ := hF n m I U _ hI ⟨s, _, hI', hD'⟩
    constructor
    · simp only [OracleProg.eval_bind]; exact hFe
    · simp only [OracleProg.queries_bind]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      have hsq : n * n ≤ (n + m) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have e1 : (n + 1) * n + n + 1 ≤ (n + m + 1) ^ 2 := by
        have : (n + 1) * n + n + 1 = (n + 1) ^ 2 := by ring
        rw [this]; exact Nat.pow_le_pow_left (by omega) 2
      have e2 : (n + n * n) + (n + n + n * n) + pC.eval (n + m) + pR.eval (n + m) ≤
          (n + m) + (n + m) + (n + m) + (n + m) ^ 2 + (n + m) ^ 2 + pC.eval (n + m) +
            pR.eval (n + m) := by omega
      have e3 := Nat.mul_le_mul e1 e2
      omega
  exact PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists h4)
    (fun n m I U X _ ⟨s, t, h⟩ => ⟨s, t, s, s, h⟩)

theorem trick_route : PolyTimeEFXFrom fun n m I U X => ∃ x t : Fin n, IsHeightOne U X ∧ x ≠ t ∧
    ¬ IsResented U X x ∧ X x = ∅ ∧ (∀ z, I.v x (U.a x z) ≤ I.v x ∅) ∧ ¬ IsResented U X t ∧
    (∀ y, y ≠ t → y ≠ x → HoldsExactlyOneUnit U X y) := by
  obtain ⟨A, pp, hA⟩ := lemma_7_5
  have h4 : PolyTimeEFXFrom4 (fun n m I U X x t _ _ => IsHeightOne U X ∧ x ≠ t ∧
      ¬ IsResented U X x ∧ X x = ∅ ∧ (∀ z, I.v x (U.a x z) ≤ I.v x ∅) ∧ ¬ IsResented U X t ∧
      (∀ y, y ≠ t → y ≠ x → HoldsExactlyOneUnit U X y)) :=
    ⟨fun n m Γ a b X x t _ _ => A n m Γ a b (tY Γ a b X x t), pp,
      fun n m I U X x t _ _ hI hP => by
        obtain ⟨h1, h2, h3, h4⟩ := trickT (U := U) hI hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1
          hP.2.2.2.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2
        exact hA n m I U _ hI ⟨h1, x, t, h2, h3, h4⟩⟩
  exact PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists h4)
    (fun n m I U X _ ⟨x, t, h⟩ => ⟨x, t, x, x, h⟩)

end EFXMultigraph.PKGD

open EFXMultigraph EFXMultigraph.PKGD in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧
        (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧ (∀ y, ¬ Resents U X t y) ∧
        (∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t s)) ∧
        ∃ p' q' : Fin n, p' ≠ s ∧ p' ≠ t ∧ q' ≠ s ∧ q' ≠ t ∧ WeakMostResents U X p' q' := by
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom.or main_route trick_route) ?_
  intro n m I U X hI ⟨hH, s, t, hsp, heo, htnr, htmax, p', q', hps, hpt, hqs, hqt, hW⟩
  by_cases hpq : p' = q'
  · right
    rw [← hpq] at hW
    have ha : U.a p' p' = ∅ := by
      have h := a_sub (U := U) p' p'
      rw [Eij_self] at h
      exact Finset.subset_empty.1 h
    refine ⟨p', t, hH, hpt, hW.1, by rw [hW.2.2.1, ha], fun z => ?_, hsp.2.2.1,
      fun y hyt _ => heo y hyt⟩
    have h := hW.2.2.2 z
    rwa [ha] at h
  · left
    exact ⟨s, t, ⟨hH, hsp, heo, htnr, htmax, p', q', hps, hpt, hqs, hqt, hpq, hW⟩⟩

