-- Prove2me | solution 1 for EFXMultigraph.lemma_D_2_ne
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:13:12.461404+00:00
-- url     : https://prove2.me/submissions/15120263-bf96-48a0-8b23-74260d27fd5f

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
import Theorems.hex_ed.hex_18.Thm_EFXMultigraph_lemma_D_1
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

variable {n m : ℕ} {I : MultigraphInstance n m}

noncomputable def d2Assign (U : UnitBundles I) (Y : Alloc n m) (i j k l : Fin n) : Alloc n m :=
  fun y => if y = l then U.a l j else if y = j then U.a j k ∪ Dset U Y j
    else if y = k then U.a k i else if y = i then ∅ else Y y

structure D2Hyp (U : UnitBundles I) (Y : Alloc n m) (i j k l : Fin n) : Prop where
  hH : IsHeightOne U Y
  hW : WeakMostResents U Y k i
  hik : i ≠ k
  hlj : Resents U Y l j
  hkl : k ≠ l
  hmax : ∀ z, I.v k (U.a k z) ≤ I.v k (U.a k i)
  hlt : I.v j (Y j) < I.v j (Dset U Y j ∪ U.a j k)
  heo : ∀ x, x ≠ k → x ≠ l → HoldsExactlyOneUnit U Y x
  hD : Disjoint (Dset U Y j) (allocated Y)

namespace D2Hyp

variable {U : UnitBundles I} {Y : Alloc n m} {i j k l : Fin n} (h : D2Hyp U Y i j k l)
include h

lemma hjl : j ≠ l := fun e => h.hlj.1 e.symm
lemma Yi : Y i = U.a i k := h.hW.2.2.1

lemma res_i {y : Fin n} (hr : Resents U Y y i) : y = k := by
  by_contra hyk
  have e : U.a i y = U.a i k := by rw [← h.hH.1.2.2.2 y i hr, h.Yi]
  obtain ⟨g, hg⟩ := resent_nonempty h.hH.1 hr
  exact Finset.disjoint_left.1 (Eij_disj I.graph i hyk) (a_sub U i y hg) (a_sub U i k (e ▸ hg))
lemma hij : i ≠ j := fun e => h.hkl (h.res_i (e ▸ h.hlj)).symm
lemma hil : i ≠ l := fun e => h.hW.2.1 j (e ▸ h.hlj)
lemma hkj : k ≠ j := fun e => h.hW.1 ⟨l, e ▸ h.hlj⟩
lemma l_nr : ¬ IsResented U Y l := resenter_not_resented h.hH h.hlj
lemma k_nr : ¬ IsResented U Y k := h.hW.1
lemma j_res : IsResented U Y j := ⟨l, h.hlj⟩

lemma Wl : d2Assign U Y i j k l l = U.a l j := by simp [d2Assign]
lemma Wj : d2Assign U Y i j k l j = U.a j k ∪ Dset U Y j := by simp [d2Assign, h.hjl]
lemma Wk : d2Assign U Y i j k l k = U.a k i := by simp [d2Assign, h.hkl, h.hkj]
lemma Wi : d2Assign U Y i j k l i = ∅ := by simp [d2Assign, h.hil, h.hij, h.hik]
lemma Wo {y : Fin n} (hl : y ≠ l) (hj : y ≠ j) (hk : y ≠ k) (hi : y ≠ i) :
    d2Assign U Y i j k l y = Y y := by simp [d2Assign, hl, hj, hk, hi]

lemma Yj : Y j = U.a j l := h.hH.1.2.2.2 l j h.hlj

lemma vj (z : Fin n) : I.v j (U.a j z) ≤ I.v j (Y j) := by
  by_cases hz : z = j
  · subst hz; rw [a_self]; exact I.mono _ _ _ (Finset.empty_subset _)
  exact not_resents_val (Ne.symm hz) (h.hH.2 l j z h.hlj)

lemma vj' : I.v j (Y j) < I.v j (U.a j k ∪ Dset U Y j) := by
  rw [Finset.union_comm]; exact h.hlt

lemma vi (z : Fin n) : I.v i (U.a i z) ≤ I.v i (U.a i k) := by
  by_cases hz : z = i
  · subst hz; rw [a_self]; exact I.mono _ _ _ (Finset.empty_subset _)
  rw [← h.Yi]; exact not_resents_val (Ne.symm hz) (h.hW.2.1 z)

lemma Dj_k : Dset U Y j ∩ I.graph.Eij j k = ∅ := by
  rw [Dset_inter, if_neg h.k_nr]
lemma Dj_l : Dset U Y j ∩ I.graph.Eij j l = ∅ := by
  rw [Dset_inter, if_neg h.l_nr]

lemma W_inter_j (z : Fin n) (hz : z ≠ k) :
    d2Assign U Y i j k l j ∩ I.graph.Eij j z = if IsResented U Y z then U.b z j else ∅ := by
  rw [h.Wj, Finset.union_inter_distrib_right, Dset_inter]
  have : U.a j k ∩ I.graph.Eij j z = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1
      (Finset.disjoint_of_subset_left (a_sub U j k) (Eij_disj I.graph j (Ne.symm hz)))
  rw [this, Finset.empty_union]

lemma Wsub (y : Fin n) : d2Assign U Y i j k l y ⊆ I.graph.E y := by
  by_cases hl : y = l
  · subst hl; rw [h.Wl]; exact (a_sub U _ _).trans (Eij_subset_E _ _ _)
  by_cases hj : y = j
  · subst hj; rw [h.Wj]
    exact Finset.union_subset ((a_sub U _ _).trans (Eij_subset_E _ _ _)) (Dset_sub_E U Y _)
  by_cases hk : y = k
  · subst hk; rw [h.Wk]; exact (a_sub U _ _).trans (Eij_subset_E _ _ _)
  by_cases hi : y = i
  · subst hi; rw [h.Wi]; exact Finset.empty_subset _
  rw [h.Wo hl hj hk hi]; exact h.hH.1.1.2 y

lemma Walloc : IsAllocation (d2Assign U Y i j k l) := by
  have hO := h.hH.1.1
  have dLJ : Disjoint (U.a l j) (U.a j k ∪ Dset U Y j) := by
    rw [Finset.disjoint_union_right]; constructor
    · exact Finset.disjoint_of_subset_left (a_sub U l j)
        (Finset.disjoint_of_subset_right (a_sub U j k) (Eij_disj_of_ne (Ne.symm h.hjl) h.hkl.symm))
    · rw [Finset.disjoint_left]; intro g hg hgD
      have : g ∈ Dset U Y j ∩ I.graph.Eij j l :=
        Finset.mem_inter.2 ⟨hgD, by rw [Eij_comm]; exact a_sub U l j hg⟩
      rw [h.Dj_l] at this; simp at this
  have dLK : Disjoint (U.a l j) (U.a k i) :=
    Finset.disjoint_of_subset_left (a_sub U l j)
      (Finset.disjoint_of_subset_right (a_sub U k i) (Eij_disj_of_ne h.hkl.symm h.hil.symm))
  have dJK : Disjoint (U.a j k ∪ Dset U Y j) (U.a k i) := by
    rw [Finset.disjoint_union_left]; constructor
    · exact Finset.disjoint_of_subset_left (a_sub U j k)
        (Finset.disjoint_of_subset_right (a_sub U k i) (Eij_disj_of_ne h.hkj.symm h.hij.symm))
    · exact Finset.disjoint_of_subset_left (Dset_sub_E U Y j)
        (Finset.disjoint_of_subset_right (a_sub U k i) (E_disj_Eij I.graph h.hkj.symm h.hij.symm))
  have dGen : ∀ y, y ≠ l → y ≠ j → y ≠ k → y ≠ i →
      Disjoint (Y y) (U.a l j) ∧ Disjoint (Y y) (U.a j k ∪ Dset U Y j) ∧ Disjoint (Y y) (U.a k i) := by
    intro y hl hj hk hi
    refine ⟨Finset.disjoint_of_subset_left (hO.2 y)
        (Finset.disjoint_of_subset_right (a_sub U l j) (E_disj_Eij I.graph hl hj)), ?_,
      Finset.disjoint_of_subset_left (hO.2 y)
        (Finset.disjoint_of_subset_right (a_sub U k i) (E_disj_Eij I.graph hk hi))⟩
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_left (hO.2 y)
        (Finset.disjoint_of_subset_right (a_sub U j k) (E_disj_Eij I.graph hj hk)),
      (Finset.disjoint_of_subset_right (sub_allocated Y y) h.hD).symm⟩
  intro y z hyz
  show Disjoint (d2Assign U Y i j k l y) (d2Assign U Y i j k l z)
  have cases : ∀ x : Fin n, (x = l ∧ d2Assign U Y i j k l x = U.a l j) ∨
      (x = j ∧ d2Assign U Y i j k l x = U.a j k ∪ Dset U Y j) ∨
      (x = k ∧ d2Assign U Y i j k l x = U.a k i) ∨ (x = i ∧ d2Assign U Y i j k l x = ∅) ∨
      (x ≠ l ∧ x ≠ j ∧ x ≠ k ∧ x ≠ i ∧ d2Assign U Y i j k l x = Y x) := by
    intro x
    by_cases hl : x = l
    · subst hl; exact Or.inl ⟨rfl, h.Wl⟩
    by_cases hj : x = j
    · subst hj; exact Or.inr (Or.inl ⟨rfl, h.Wj⟩)
    by_cases hk : x = k
    · subst hk; exact Or.inr (Or.inr (Or.inl ⟨rfl, h.Wk⟩))
    by_cases hi : x = i
    · subst hi; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.Wi⟩)))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hl, hj, hk, hi, h.Wo hl hj hk hi⟩)))
  rcases cases y with ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨rfl, ey⟩ | ⟨y1, y2, y3, y4, ey⟩ <;>
  rcases cases z with ⟨rfl, ez⟩ | ⟨rfl, ez⟩ | ⟨rfl, ez⟩ | ⟨rfl, ez⟩ | ⟨z1, z2, z3, z4, ez⟩ <;>
  first
  | exact absurd rfl hyz
  | (rw [ey, ez]
     first
     | exact Finset.disjoint_empty_left _
     | exact Finset.disjoint_empty_right _
     | exact dLJ | exact dLJ.symm | exact dLK | exact dLK.symm | exact dJK | exact dJK.symm
     | exact (dGen _ y1 y2 y3 y4).1 | exact (dGen _ y1 y2 y3 y4).2.1 | exact (dGen _ y1 y2 y3 y4).2.2
     | exact (dGen _ z1 z2 z3 z4).1.symm | exact (dGen _ z1 z2 z3 z4).2.1.symm
     | exact (dGen _ z1 z2 z3 z4).2.2.symm
     | exact hO.1 hyz)

lemma WO : IsOrientation I.graph (d2Assign U Y i j k l) := ⟨h.Walloc, h.Wsub⟩

lemma holdW (y : Fin n) (hyi : y ≠ i) : ∀ z, z ≠ y →
    Holds I.graph (d2Assign U Y i j k l) y z (U.a y z) ∨
      Holds I.graph (d2Assign U Y i j k l) y z (U.b z y) ∨
      Holds I.graph (d2Assign U Y i j k l) y z ∅ := by
  intro z hzy
  by_cases hl : y = l
  · subst hl; exact holds_single U h.hjl (Or.inl h.Wl) z hzy
  by_cases hk : y = k
  · subst hk; exact holds_single U h.hik (Or.inl h.Wk) z hzy
  by_cases hj : y = j
  · subst hj
    unfold Holds
    by_cases hzk : z = k
    · subst hzk; left
      rw [h.Wj, Finset.union_inter_distrib_right, h.Dj_k, Finset.union_empty]
      exact Finset.inter_eq_left.2 (a_sub U _ _)
    rw [h.W_inter_j z hzk]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · unfold Holds; rw [h.Wo hl hj hk hyi]; exact (h.hH.1.2.1 y).1 z hzy

end D2Hyp

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m}

noncomputable def d2X (U : UnitBundles I) (Y : Alloc n m) (i j k l : Fin n) (B : Finset (Fin m)) :
    Alloc n m :=
  Function.update (d2Assign U Y i j k l) i B

namespace D2Hyp

variable {U : UnitBundles I} {Y : Alloc n m} {i j k l : Fin n} (h : D2Hyp U Y i j k l)
include h

lemma X_i (B : Finset (Fin m)) : d2X U Y i j k l B i = B := by
  simp [d2X]

omit h in
lemma X_ne (B : Finset (Fin m)) {y : Fin n} (hy : y ≠ i) :
    d2X U Y i j k l B y = d2Assign U Y i j k l y := by
  simp [d2X, Function.update_of_ne hy]

lemma bki_free : FreeCandidate U (d2Assign U Y i j k l) i (U.b k i) := by
  refine ⟨⟨k, Ne.symm h.hik, Or.inr rfl⟩, ?_⟩
  apply unalloc_of h.WO (b_sub U k i)
  · rw [h.Wk]; exact (U.disjoint k i).symm
  · rw [h.Wi]; exact Finset.disjoint_empty_right _

variable {B : Finset (Fin m)} (hB : IsChoose U (d2Assign U Y i j k l) i B)
include hB

lemma Bfree : FreeCandidate U (d2Assign U Y i j k l) i B := (hB.1 ⟨_, h.bki_free⟩).1
lemma Bmax : ∀ C, FreeCandidate U (d2Assign U Y i j k l) i C → I.v i C ≤ I.v i B :=
  (hB.1 ⟨_, h.bki_free⟩).2

lemma Bsub : ∃ z0, z0 ≠ i ∧ (B = U.a i z0 ∨ B = U.b z0 i) := by
  obtain ⟨⟨z0, hz0, hf⟩, -⟩ := h.Bfree hB
  exact ⟨z0, hz0, hf⟩

lemma XO : IsOrientation I.graph (d2X U Y i j k l B) := by
  refine ⟨isAllocation_update_free h.Walloc h.Wi (h.Bfree hB).2, ?_⟩
  intro y
  by_cases hy : y = i
  · subst hy; rw [h.X_i]
    obtain ⟨z0, -, hf⟩ := h.Bsub hB
    rcases hf with e | e <;> rw [e]
    · exact (a_sub U _ _).trans (Eij_subset_E _ _ _)
    · exact (b_sub U _ _).trans (Eij_subset_E' _ _ _)
  · rw [X_ne B hy]; exact h.Wsub y

lemma allocW_sub : allocated (d2Assign U Y i j k l) ⊆ allocated (d2X U Y i j k l B) := by
  intro g hg
  obtain ⟨y, hy⟩ := mem_allocated.1 hg
  have hyi : y ≠ i := by intro e; subst e; rw [h.Wi] at hy; simp at hy
  exact mem_allocated.2 ⟨y, by rw [X_ne B hyi]; exact hy⟩

lemma holdX (y : Fin n) : ∀ z, z ≠ y →
    Holds I.graph (d2X U Y i j k l B) y z (U.a y z) ∨
      Holds I.graph (d2X U Y i j k l B) y z (U.b z y) ∨
      Holds I.graph (d2X U Y i j k l B) y z ∅ := by
  intro z hzy
  by_cases hy : y = i
  · subst hy
    obtain ⟨z0, hz0, hf⟩ := h.Bsub hB
    exact holds_single U hz0 (by rw [h.X_i]; exact hf) z hzy
  · unfold Holds; rw [X_ne B hy]; exact h.holdW y hy z hzy

omit hB in
lemma gen_eq {z : Fin n} (hl : z ≠ l) (hj : z ≠ j) (hk : z ≠ k) (hi : z ≠ i) :
    d2X U Y i j k l B z = Y z := by
  rw [X_ne B hi, h.Wo hl hj hk hi]

omit hB in

lemma res_target {y z : Fin n} (hr : Resents U Y y z) (hy : y ≠ k) (hyj : z ≠ j) :
    z ≠ l ∧ z ≠ j ∧ z ≠ k ∧ z ≠ i := by
  refine ⟨fun e => h.l_nr ⟨y, e ▸ hr⟩, hyj, fun e => h.k_nr ⟨y, e ▸ hr⟩, fun e => ?_⟩
  exact hy (h.res_i (e ▸ hr))

lemma valX (y : Fin n) : ∀ C, U.IsUnit C → Disjoint C (allocated (d2X U Y i j k l B)) →
    I.v y C ≤ I.v y (d2X U Y i j k l B y) := by
  have hOY := h.hH.1.1
  have hUY := h.hH.1.2.1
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
    obtain ⟨z1, z2, z3, z4⟩ := h.res_target hres (Ne.symm h.hkl) hzj
    have hXz : d2X U Y i j k y B z = U.a z y := by rw [h.gen_eq z1 z2 z3 z4]; exact h.hH.1.2.2.2 y z hres
    have hdz : Disjoint C (U.a z y) := by
      rw [← hXz]; exact Finset.disjoint_of_subset_right (sub_allocated _ z) hd
    exact le_trans (caseC hOY hUY hf hdz) h.hlj.2.le
  by_cases hyj : y = j
  · subst hyj; rw [h.Wj]
    exact le_trans (four_le_a U hf) (le_trans (h.vj z) h.vj'.le)
  by_cases hyk : y = k
  · subst hyk; rw [h.Wk]
    exact le_trans (four_le_a U hf) (h.hmax z)
  rw [h.Wo hyl hyj hyk hyi]
  by_cases hres : Resents U Y y z
  · have hzj : z ≠ j := by intro e; subst e; exact hyl (resent_unique h.hH.1 hres h.hlj)
    obtain ⟨z1, z2, z3, z4⟩ := h.res_target hres hyk hzj
    have hXz : d2X U Y i j k l B z = U.a z y := by rw [h.gen_eq z1 z2 z3 z4]; exact h.hH.1.2.2.2 y z hres
    have hdz : Disjoint C (U.a z y) := by
      rw [← hXz]; exact Finset.disjoint_of_subset_right (sub_allocated _ z) hd
    exact caseC hOY hUY hf hdz
  · exact le_trans (four_le_a U hf) (not_resents_val (Ne.symm hzy) hres)

lemma XU : IsUnitary U (d2X U Y i j k l B) := fun y => ⟨h.holdX hB y, h.valX hB y⟩

lemma i_arc {z : Fin n} (hz : Resents U (d2X U Y i j k l B) i z) :
    z = k ∨ (z ≠ l ∧ z ≠ j ∧ z ≠ k ∧ z ≠ i ∧ Y z = U.a z i ∧ (U.a z i).Nonempty) := by
  have hnf : ¬ Disjoint (U.a i z) (allocated (d2Assign U Y i j k l)) := by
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
  by_cases hzl : y = l
  · exfalso; subst hzl; rw [h.Wl] at hgy
    exact Finset.disjoint_left.1 (Eij_disj I.graph y (Ne.symm h.hij)) (a_sub U _ _ hgy) hgE'
  by_cases hzj : y = j
  · exfalso; subst hzj
    have : g ∈ d2Assign U Y i y k l y ∩ I.graph.Eij y i := Finset.mem_inter.2 ⟨hgy, hgE'⟩
    rw [h.W_inter_j i h.hik] at this
    split_ifs at this
    · exact Finset.disjoint_left.1 (U.disjoint i y) hga this
    · simp at this
  have hzi : y ≠ i := hz.1.symm
  have hmem : g ∈ d2Assign U Y i j k l y ∩ I.graph.Eij y i := Finset.mem_inter.2 ⟨hgy, hgE'⟩
  have hhold : d2Assign U Y i j k l y ∩ I.graph.Eij y i = U.a y i := by
    rcases h.holdW y hzi i (Ne.symm hzi) with e | e | e
    · exact e
    · exfalso; have e' : d2Assign U Y i j k l y ∩ I.graph.Eij y i = U.b i y := e
      rw [e'] at hmem; exact Finset.disjoint_left.1 (U.disjoint i y) hga hmem
    · exfalso; have e' : d2Assign U Y i j k l y ∩ I.graph.Eij y i = ∅ := e
      rw [e'] at hmem; simp at hmem
  rw [h.Wo hzl hzj hzk hzi] at hhold hmem
  have hne : (Y y ∩ I.graph.Eij y i).Nonempty := ⟨g, hmem⟩
  refine ⟨hzl, hzj, hzk, hzi, ?_, ?_⟩
  · rw [← heo_eq_inter (h.heo y hzk hzl) hne, hhold]
  · rw [← hhold]; exact hne

lemma arcs (y z : Fin n) (hr : Resents U (d2X U Y i j k l B) y z) :
    (Resents U Y y z ∧ y ≠ i ∧ z ≠ i) ∨ (y = i ∧ ¬ IsResented U Y z) := by
  by_cases hyi : y = i
  · subst hyi; right; refine ⟨rfl, ?_⟩
    rcases h.i_arc hB hr with rfl | ⟨-, -, -, -, hYz, hne⟩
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
  have hr' : Resents U Y y z := by
    by_cases hyl : y = l
    · subst hyl
      have h2 := hr.2; rw [X_ne B hyi, h.Wl] at h2
      exact ⟨hr.1, lt_trans h.hlj.2 h2⟩
    by_cases hyj : y = j
    · exfalso; subst hyj
      have h2 := hr.2; rw [X_ne B hyi, h.Wj] at h2
      linarith [h.vj z, h.vj']
    by_cases hyk : y = k
    · exfalso; subst hyk
      have h2 := hr.2; rw [X_ne B hyi, h.Wk] at h2
      linarith [h.hmax z]
    exact (resents_of_eq (h.gen_eq hyl hyj hyk hyi)).1 hr
  refine ⟨hr', hyi, fun e => ?_⟩
  subst e
  have := h.res_i hr'
  subst this
  have h2 := hr.2; rw [X_ne B hyi, h.Wk] at h2
  exact lt_irrefl _ h2

lemma basicX (y z : Fin n) (hr : Resents U (d2X U Y i j k l B) y z) :
    d2X U Y i j k l B z = U.a z y := by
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
    obtain ⟨z1, z2, z3, z4⟩ := h.res_target hr' hyk hzj
    rw [h.gen_eq z1 z2 z3 z4]; exact h.hH.1.2.2.2 y z hr'
  · rcases h.i_arc hB hr with rfl | ⟨z1, z2, z3, z4, hYz, -⟩
    · rw [X_ne B (Ne.symm h.hik), h.Wk]
    · rw [h.gen_eq z1 z2 z3 z4, hYz]

lemma forestX : ResentForest U (d2X U Y i j k l B) ∧ ¬ IsResented U (d2X U Y i j k l B) i ∧
    (∀ x y z, Resents U (d2X U Y i j k l B) x y → Resents U (d2X U Y i j k l B) y z →
      x = i ∨ y = i ∨ z = i) :=
  forest_of h.hH i (h.arcs hB)

lemma XB : IsBasic U (d2X U Y i j k l B) :=
  ⟨h.XO hB, h.XU hB, (h.forestX hB).1, h.basicX hB⟩

lemma k_noresent (y : Fin n) : ¬ Resents U (d2X U Y i j k l B) k y := by
  intro hr
  have h2 := hr.2; rw [X_ne B (Ne.symm h.hik), h.Wk] at h2
  linarith [h.hmax y]

lemma j_noresent (y : Fin n) : ¬ Resents U (d2X U Y i j k l B) j y := by
  intro hr
  have h2 := hr.2; rw [X_ne B h.hij.symm, h.Wj] at h2
  linarith [h.vj y, h.vj']

lemma l_nrX : ¬ IsResented U (d2X U Y i j k l B) l := by
  rintro ⟨y, hy⟩
  rcases h.arcs hB y l hy with ⟨hr, -, -⟩ | ⟨rfl, -⟩
  · exact h.l_nr ⟨y, hr⟩
  · rcases h.i_arc hB hy with e | ⟨z1, -⟩
    · exact h.hkl e.symm
    · exact z1 rfl

lemma j_nrX : ¬ IsResented U (d2X U Y i j k l B) j := by
  rintro ⟨y, hy⟩
  rcases h.arcs hB y j hy with ⟨hr, hyi, -⟩ | ⟨rfl, -⟩
  · have := resent_unique h.hH.1 hr h.hlj
    subst this
    have h2 := hy.2; rw [X_ne B hyi, h.Wl] at h2
    exact lt_irrefl _ h2
  · rcases h.i_arc hB hy with e | ⟨-, z2, -⟩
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
      (Disjoint (d2X U Y i j k l B i0) (U.a i0 r) ∨ Disjoint (d2X U Y i j k l B i0) (U.a r i0)) := by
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
    · rw [X_ne B h.hij.symm, h.Wj, Finset.disjoint_union_left]
      have harj : U.a r j ⊆ I.graph.Eij j r := by rw [Eij_comm]; exact a_sub U r j
      constructor
      · exact Finset.disjoint_of_subset_left (a_sub U j k)
          (Finset.disjoint_of_subset_right harj (Eij_disj I.graph j (Ne.symm hrk)))
      · rw [Finset.disjoint_left]; intro g hgD hga
        have hmem : g ∈ Dset U Y j ∩ I.graph.Eij j r := Finset.mem_inter.2 ⟨hgD, harj hga⟩
        rw [Dset_inter] at hmem
        split_ifs at hmem
        · exact Finset.disjoint_left.1 (U.disjoint r j) hga hmem
        · simp at hmem

lemma h4 : ∀ x, x ∉ ({l, j, k} : Finset (Fin n)) → HoldsExactlyOneUnit U (d2X U Y i j k l B) x := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨hxl, hxj, hxk⟩ := hx
  by_cases hxi : x = i
  · subst hxi
    obtain ⟨z0, hz0, hf⟩ := h.Bsub hB
    exact ⟨z0, hz0, by rw [h.X_i]; exact hf⟩
  · exact (heo_congr (h.gen_eq hxl hxj hxk hxi)).2 (h.heo x hxk hxl)

end D2Hyp

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ} {I : MultigraphInstance n m}

def D1Pre (U : UnitBundles I) (X : Alloc n m) : Prop :=
  IsHeightOne U X ∧ ∃ s t : Fin n, IsSupportPair U X s t ∧
    (∀ x, x ≠ t → HoldsExactlyOneUnit U X x) ∧ (∀ y, ¬ Resents U X t y) ∧
    (∀ B, U.IsUnit B → I.v t B ≤ I.v t (U.a t s)) ∧
    ∃ p' q' : Fin n, p' ≠ s ∧ p' ≠ t ∧ q' ≠ s ∧ q' ≠ t ∧ WeakMostResents U X p' q'

namespace D2Hyp

variable {U : UnitBundles I} {Y : Alloc n m} {i j k l : Fin n} (h : D2Hyp U Y i j k l)
include h

lemma hk_mem : k ∈ ({l, j, k} : Finset (Fin n)) := by simp

variable {B : Finset (Fin m)} (hB : IsChoose U (d2Assign U Y i j k l) i B)
include hB

lemma rt_bound (hI : I.Cancelable) :
    ∀ len Xs roots, ReduceTreesPrefix U (d2X U Y i j k l B) i len Xs roots → len ≤ n :=
  (lemma_4_3g I hI U _ (h.XB hB) {l, j, k} i h.i_notin k h.hk_mem (h.h1g hB)
    ⟨Or.inl (by rw [X_ne B (Ne.symm h.hik), h.Wk]), h.k_noresent hB⟩ (h.forestX hB).2.1
    (h.h4 hB)).2.1

lemma rt_progress (hI : I.Cancelable) :
    ∀ len Xs roots, ReduceTreesPrefix U (d2X U Y i j k l B) i len Xs roots →
      TreeHeightGtOne U (Xs len) (roots len) → ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j :=
  fun len Xs roots hpre hH =>
    reduceTrees_progress_43g I hI U _ (h.XB hB) {l, j, k} i h.i_notin k h.hk_mem (h.h1g hB)
      ⟨Or.inl (by rw [X_ne B (Ne.symm h.hik), h.Wk]), h.k_noresent hB⟩ (h.forestX hB).2.1
      (h.h4 hB) len Xs roots hpre hH

theorem post (hI : I.Cancelable) (Xs : Alloc n m) (len : ℕ)
    (hrun : ReduceTreesRun U (d2X U Y i j k l B) i Xs len) : D1Pre U Xs := by
  have hXk : d2X U Y i j k l B k = U.a k i := by rw [X_ne B (Ne.symm h.hik), h.Wk]
  have hXl : d2X U Y i j k l B l = U.a l j := by rw [X_ne B h.hil.symm, h.Wl]
  obtain ⟨hHs, hsame, hnr, -, hins⟩ :=
    lemma_4_6g I hI U _ (h.XB hB) {l, j, k} i h.i_notin k h.hk_mem (h.h1g hB)
      ⟨hXk, h.k_noresent hB⟩ ⟨(h.forestX hB).2.1, (h.forestX hB).2.2⟩ (h.h4 hB) Xs len hrun
  have h43 := (lemma_4_3g I hI U _ (h.XB hB) {l, j, k} i h.i_notin k h.hk_mem (h.h1g hB)
    ⟨Or.inl hXk, h.k_noresent hB⟩ (h.forestX hB).2.1 (h.h4 hB)).2.2 Xs len hrun
  have hsl : Xs l = U.a l j := by rw [hsame l (by simp), hXl]
  have hsk : Xs k = U.a k i := by rw [hsame k (by simp), hXk]
  have hsj : Xs j = d2X U Y i j k l B j := hsame j (by simp)
  refine ⟨hHs, l, j, ⟨Ne.symm h.hjl, hnr l (by simp) h.hkl.symm (h.l_nrX hB),
    hnr j (by simp) h.hkj.symm (h.j_nrX hB), Or.inl hsl⟩, ?_, ?_, ?_, i, k, h.hil, h.hij,
    h.hkl, h.hkj, hins, ?_, hsk, h.vi⟩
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

end D2Hyp

end EFXMultigraph.PKGD

namespace EFXMultigraph.PKGD

open EFXMultigraph

variable {n m : ℕ}

def resQ (a : Fin n → Fin n → Finset (Fin m)) (Y : Alloc n m) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun u => (u, Y u)) ++
    ((List.finRange n) ×ˢ (List.finRange n)).map (fun p => (p.1, a p.1 p.2))

lemma resQ_length (a : Fin n → Fin n → Finset (Fin m)) (Y : Alloc n m) :
    (resQ a Y).length = n + n * n := by
  simp [resQ, List.length_product]

lemma resQ_mem1 (a : Fin n → Fin n → Finset (Fin m)) (Y : Alloc n m) (u : Fin n) :
    (u, Y u) ∈ resQ a Y := by
  simp [resQ]

lemma resQ_mem2 (a : Fin n → Fin n → Finset (Fin m)) (Y : Alloc n m) (u x : Fin n) :
    (u, a u x) ∈ resQ a Y := by
  simp only [resQ, List.mem_append, List.mem_map]
  right; exact ⟨(u, x), by simp, rfl⟩

noncomputable def DsetW (a b : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ)
    (Y : Alloc n m) (j : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter (fun x => ∃ u, u ≠ x ∧ w u (Y u) < w u (a u x))).biUnion (fun x => b x j)

noncomputable def d2AssignW (a b : Fin n → Fin n → Finset (Fin m)) (w : Fin n → Finset (Fin m) → ℝ)
    (Y : Alloc n m) (i j k l : Fin n) : Alloc n m :=
  fun y => if y = l then a l j else if y = j then a j k ∪ DsetW a b w Y j
    else if y = k then a k i else if y = i then ∅ else Y y

lemma DsetW_eq {I : MultigraphInstance n m} (U : UnitBundles I) (Y : Alloc n m) (j : Fin n) :
    DsetW U.a U.b (OracleProg.restrictTo (resQ U.a Y) I.v) Y j = Dset U Y j := by
  unfold DsetW Dset resentedSet IsResented Resents
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, hlt⟩
    refine ⟨u, hu, ?_⟩
    rwa [OracleProg.restrictTo_of_mem (resQ_mem1 _ _ _),
      OracleProg.restrictTo_of_mem (resQ_mem2 _ _ _ _)] at hlt
  · rintro ⟨u, hu, hlt⟩
    refine ⟨u, hu, ?_⟩
    rwa [OracleProg.restrictTo_of_mem (resQ_mem1 _ _ _),
      OracleProg.restrictTo_of_mem (resQ_mem2 _ _ _ _)]

lemma d2AssignW_eq {I : MultigraphInstance n m} (U : UnitBundles I) (Y : Alloc n m) (i j k l : Fin n) :
    d2AssignW U.a U.b (OracleProg.restrictTo (resQ U.a Y) I.v) Y i j k l = d2Assign U Y i j k l := by
  unfold d2AssignW d2Assign; rw [DsetW_eq]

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

variable {n m : ℕ}

lemma Dset_congr {I : MultigraphInstance n m} {U : UnitBundles I} {X Y : Alloc n m}
    (h : Resents U Y = Resents U X) (j : Fin n) : Dset U Y j = Dset U X j := by
  unfold Dset resentedSet IsResented; rw [h]

lemma pad_heo {I : MultigraphInstance n m} {U : UnitBundles I} {X : Alloc n m}
    (hH : IsHeightOne U X) {l j : Fin n} (hlj : Resents U X l j)
    (hamo : ∀ x, x ≠ l → HoldsAtMostOneUnit U X x) (x : Fin n) (hxl : x ≠ l) :
    HoldsExactlyOneUnit U (padR I.graph U.a U.b X) x := by
  have hXj : X j = U.a j l := hH.1.2.2.2 l j hlj
  rcases hamo x hxl with h0 | hh
  · have hxj : x ≠ j := by
      intro e
      have hn := resent_nonempty hH.1 hlj
      rw [← hXj, ← e, h0] at hn; simp at hn
    apply padR_heo X x h0
    refine ⟨j, Ne.symm hxj, ?_, ?_⟩
    · rw [hXj]; exact (resent_nonempty hH.1 hlj).ne_empty
    · rw [hXj, Eij_comm]
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left (a_sub U j l) (Eij_disj I.graph j (Ne.symm hxl)))
  · exact (heo_congr (padR_of_heo X x hh)).2 hh

theorem d2_pre {I : MultigraphInstance n m} (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (i j k l : Fin n) (hH : IsHeightOne U X) (hlj : Resents U X l j)
    (hW : WeakMostResents U X k i) (hamo : ∀ x, x ≠ l → HoldsAtMostOneUnit U X x)
    (hlt : I.v j (X j) < I.v j (Dset U X j ∪ U.a j k)) (hkl : k ≠ l) (hik : i ≠ k) :
    D2Hyp U (padR I.graph U.a U.b X) i j k l := by
  have hR := padR_resents (U := U) X hH.1
  have hYH := padR_heightOne (U := U) X hH
  have hXj : X j = U.a j l := hH.1.2.2.2 l j hlj
  have hYj : padR I.graph U.a U.b X j = X j := padR_of_heo X j ⟨l, hlj.1, Or.inl hXj⟩
  have hYi : padR I.graph U.a U.b X i = X i := padR_of_heo X i ⟨k, Ne.symm hik, Or.inl hW.2.2.1⟩
  have hDY := Dset_congr hR j
  have hlj' : Resents U (padR I.graph U.a U.b X) l j := by rw [hR]; exact hlj
  have hW' : WeakMostResents U (padR I.graph U.a U.b X) k i := by
    refine ⟨?_, ?_, ?_, hW.2.2.2⟩
    · unfold IsResented; rw [hR]; exact hW.1
    · intro w; rw [hR]; exact hW.2.1 w
    · rw [hYi]; exact hW.2.2.1
  refine ⟨hYH, hW', hik, hlj', hkl, hW.2.2.2, by rw [hYj, hDY]; exact hlt,
    fun x _ hxl => pad_heo hH hlj hamo x hxl, ?_⟩
  have hjres : IsResented U (padR I.graph U.a U.b X) j := ⟨l, hlj'⟩
  exact ((observation_3_2 I hI U _ hYH.1).2 j hjres
    (fun k' hk' => resenter_not_resented hYH hk') (fun y => hYH.2 l j y hlj')).2

theorem degen_pre {I : MultigraphInstance n m} (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (j k l : Fin n) (hH : IsHeightOne U X) (hlj : Resents U X l j)
    (hW : WeakMostResents U X k k) (hamo : ∀ x, x ≠ l → HoldsAtMostOneUnit U X x) (hkl : k ≠ l) :
    IsHeightOne U (tY I.graph U.a U.b (Function.update (padR I.graph U.a U.b X) k ∅) k l) ∧
      ∃ s t : Fin n,
        IsSupportPair U (tY I.graph U.a U.b (Function.update (padR I.graph U.a U.b X) k ∅) k l) s t ∧
        (∀ x, x ≠ t → HoldsExactlyOneUnit U
          (tY I.graph U.a U.b (Function.update (padR I.graph U.a U.b X) k ∅) k l) x) ∧
        ∀ y, ¬ Resents U (tY I.graph U.a U.b (Function.update (padR I.graph U.a U.b X) k ∅) k l) s y := by
  set Z := padR I.graph U.a U.b X with hZ
  set Y := Function.update Z k ∅ with hY
  have hZH : IsHeightOne U Z := padR_heightOne (U := U) X hH
  have hR : Resents U Z = Resents U X := padR_resents (U := U) X hH.1
  have hind : ∀ z, I.v k (U.a k z) ≤ I.v k ∅ := fun z => by
    have := hW.2.2.2 z; rwa [a_self] at this
  have hknr : ∀ y, ¬ Resents U X y k := fun y hy => hW.1 ⟨y, hy⟩
  have hYk : Y k = ∅ := by simp [hY]
  have hYo : ∀ y, y ≠ k → Y y = Z y := fun y hy => by simp [hY, Function.update_of_ne hy]
  have hYres : ∀ y z, Resents U Y y z → Resents U X y z ∧ y ≠ k ∧ z ≠ k := by
    intro y z hr
    have hyk : y ≠ k := by
      intro e
      have h2 := hr.2; rw [e, hYk] at h2; linarith [hind z]
    have hrZ : Resents U Z y z := (resents_of_eq (hYo y hyk)).1 hr
    have hrX : Resents U X y z := by rw [← hR]; exact hrZ
    exact ⟨hrX, hyk, fun e => hknr y (e ▸ hrX)⟩
  have hsub : ∀ y, Y y ⊆ Z y := fun y => by
    by_cases hy : y = k
    · rw [hy, hYk]; exact Finset.empty_subset _
    · rw [hYo y hy]
  have hZO := hZH.1.1
  have hO : IsOrientation I.graph Y :=
    ⟨fun y z hyz => Finset.disjoint_of_subset_left (hsub y)
      (Finset.disjoint_of_subset_right (hsub z) (hZO.1 hyz)), fun y => (hsub y).trans (hZO.2 y)⟩
  have hpat : ∀ y z, z ≠ y → Holds I.graph Y y z (U.a y z) ∨ Holds I.graph Y y z (U.b z y) ∨
      Holds I.graph Y y z ∅ := by
    intro y z hz
    by_cases hy : y = k
    · right; right; unfold Holds; rw [hy, hYk]; exact Finset.empty_inter _
    · unfold Holds; rw [hYo y hy]; exact (hZH.1.2.1 y).1 z hz
  have hYH : IsHeightOne U Y := heightOne_of hZH hO hpat (fun y z hr => by
    obtain ⟨hrX, hyk, hzk⟩ := hYres y z hr
    exact ⟨by rw [hR]; exact hrX, hYo z hzk, by rw [hYo y hyk]⟩)
  have hxnr : ¬ IsResented U Y k := fun ⟨y, hy⟩ => (hYres y k hy).2.2 rfl
  have htnr : ¬ IsResented U Y l := fun ⟨y, hy⟩ =>
    resenter_not_resented hH hlj ⟨y, (hYres y l hy).1⟩
  have heo : ∀ y, y ≠ l → y ≠ k → HoldsExactlyOneUnit U Y y := fun y hyl hyk =>
    (heo_congr (hYo y hyk)).2 (pad_heo hH hlj hamo y hyl)
  obtain ⟨h1, h2, h3, h4⟩ := trickT (U := U) hI hYH hkl hxnr hYk hind htnr heo
  exact ⟨h1, k, l, h2, h3, h4⟩

theorem d2_generic_route : PolyTimeEFXFrom fun n m I U X => ∃ i j k l : Fin n,
    IsHeightOne U X ∧ Resents U X l j ∧ WeakMostResents U X k i ∧
    (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) ∧
    k ≠ l ∧ i ≠ k := by
  obtain ⟨C, pC, hC⟩ := choose_poly
  obtain ⟨RT, pRT, hRT⟩ := reduceTrees_poly
  obtain ⟨A, pA, hA⟩ := lemma_D_1
  have h4 : PolyTimeEFXFrom4 (fun n m I U X i j k l =>
      IsHeightOne U X ∧ Resents U X l j ∧ WeakMostResents U X k i ∧
      (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) ∧
      k ≠ l ∧ i ≠ k) := by
    refine ⟨fun n m Γ a b X i j k l =>
      OracleProg.bind (OracleProg.ask (resQ a (padR Γ a b X))) (fun w =>
        OracleProg.bind (C n m Γ a b (d2AssignW a b w (padR Γ a b X) i j k l) i) (fun B =>
          OracleProg.bind (RT n m Γ a b (Function.update (d2AssignW a b w (padR Γ a b X) i j k l) i B) i)
            (fun Xs => A n m Γ a b Xs))),
      Polynomial.X + Polynomial.X ^ 2 + pC + pRT + pA, ?_⟩
    intro n m I U X i j k l hI hP
    obtain ⟨hH, hlj, hW, hamo, hlt, hkl, hik⟩ := hP
    have h := d2_pre hI U X i j k l hH hlj hW hamo hlt hkl hik
    simp only [OracleProg.eval_bind, OracleProg.queries_bind, OracleProg.eval_ask,
      OracleProg.queries_ask, d2AssignW_eq, resQ_length]
    obtain ⟨hBc, hqC⟩ := hC n m I U (d2Assign U (padR I.graph U.a U.b X) i j k l) i
    obtain ⟨⟨len, hrun⟩, hqRT⟩ := hRT n m I U
      (d2X U (padR I.graph U.a U.b X) i j k l ((C n m I.graph U.a U.b
        (d2Assign U (padR I.graph U.a U.b X) i j k l) i).eval I.v)) i
      (h.rt_bound hBc hI) (h.rt_progress hBc hI)
    have hpre := h.post hBc hI _ len hrun
    obtain ⟨hEFX, hqA⟩ := hA n m I U _ hI hpre
    refine ⟨hEFX, ?_⟩
    have hnm : n + n * n ≤ (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ).eval (n + m) := by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
      nlinarith
    simp only [Polynomial.eval_add] at hnm ⊢
    unfold d2X at hqRT hqA
    omega
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists h4) ?_
  intro n m I U X _ ⟨i, j, k, l, h⟩
  exact ⟨i, j, k, l, h⟩

theorem d2_degen_route : PolyTimeEFXFrom fun n m I U X => ∃ j k l : Fin n,
    IsHeightOne U X ∧ Resents U X l j ∧ WeakMostResents U X k k ∧
    (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ k ≠ l := by
  obtain ⟨A, pp, hA⟩ := lemma_7_5
  have h4 : PolyTimeEFXFrom4 (fun n m I U X j k l _ =>
      IsHeightOne U X ∧ Resents U X l j ∧ WeakMostResents U X k k ∧
      (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ k ≠ l) :=
    ⟨fun n m Γ a b X j k l _ => A n m Γ a b (tY Γ a b (Function.update (padR Γ a b X) k ∅) k l), pp,
      fun n m I U X j k l _ hI hP => hA n m I U _ hI
        (degen_pre hI U X j k l hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2)⟩
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists h4) ?_
  intro n m I U X _ ⟨j, k, l, h⟩
  exact ⟨j, k, l, j, h⟩

end EFXMultigraph.PKGD

open EFXMultigraph EFXMultigraph.PKGD in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ i j k l : Fin n, k ≠ l ∧ Resents U X l j ∧ WeakMostResents U X k i ∧
        (∀ x, x ≠ l → HoldsAtMostOneUnit U X x) ∧ I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) := by
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom.or d2_generic_route d2_degen_route) ?_
  intro n m I U X _ ⟨hH, i, j, k, l, hkl, hlj, hW, hamo, hlt⟩
  by_cases hik : i = k
  · right
    rw [hik] at hW
    exact ⟨j, k, l, hH, hlj, hW, hamo, hkl⟩
  · left
    exact ⟨i, j, k, l, hH, hlj, hW, hamo, hlt, hkl, hik⟩

