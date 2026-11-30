-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.LS.approx_analysis
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:04:53.157883+00:00
-- url     : https://prove2.me/submissions/323c0c41-82b1-4dcd-aa45-682e339dad90

import Theorems.hex_fe.hex_ad.Thm_FacilityIncompatibilities_UniformMatroid_lemma_8
import Theorems.hex_22.hex_c4.Thm_FacilityIncompatibilities_UniformMatroid_lemma_9
import Theorems.hex_d7.hex_ed.Thm_FacilityIncompatibilities_UniformMatroid_lemma_12
import Theorems.hex_c4.hex_16.Thm_FacilityIncompatibilities_UniformMatroid_lemma_14
set_option autoImplicit false
open scoped ENNReal
namespace FacilityIncompatibilities.UniformMatroid.LS.AN
open MeasureTheory
variable {C : Type*} [Fintype C]
theorem mw_ge (M : Matroid C) (z : C → ℝ) (T : Finset C) (hT : M.Indep (T : Set C)) :
    ∑ j ∈ T, z j ≤ matroidMaxWeight M z := by
  unfold matroidMaxWeight
  exact le_ciSup (f := fun T : {T : Finset C // M.Indep (T : Set C)} => ∑ j ∈ T.1, z j)
    (Set.finite_range _).bddAbove ⟨T, hT⟩
theorem mw_le (M : Matroid C) (z : C → ℝ) (c : ℝ)
    (h : ∀ T : Finset C, M.Indep (T : Set C) → ∑ j ∈ T, z j ≤ c) : matroidMaxWeight M z ≤ c := by
  unfold matroidMaxWeight
  have : Nonempty {T : Finset C // M.Indep (T : Set C)} := ⟨⟨∅, by simp⟩⟩
  exact ciSup_le fun T => h T.1 T.2
theorem mw_nonneg (M : Matroid C) (z : C → ℝ) : 0 ≤ matroidMaxWeight M z := by
  have := mw_ge M z ∅ (by simp)
  simpa using this
theorem mw_mono (M : Matroid C) (z z' : C → ℝ) (h : ∀ j, z j ≤ z' j) :
    matroidMaxWeight M z ≤ matroidMaxWeight M z' :=
  mw_le M z _ fun T hT => (Finset.sum_le_sum fun j _ => h j).trans (mw_ge M z' T hT)
theorem mw_submod (M : Matroid C) (z z' : C → ℝ) :
    matroidMaxWeight M (fun j => max (z j) (z' j)) + matroidMaxWeight M (fun j => min (z j) (z' j)) ≤
      matroidMaxWeight M z + matroidMaxWeight M z' := by
  set R : Set C → ℝ≥0∞ := fun s => ((M.eRk s : ℕ∞) : ℝ≥0∞) with hR
  have hmeas : ∀ w : C → ℝ, Measurable (fun t : ℝ => R {j | t ≤ w j}) := by
    intro w
    apply Antitone.measurable
    intro t t' htt'
    apply ENat.toENNReal_le.2
    apply M.eRk_mono
    intro j hj
    exact le_trans htt' hj
  have h8 := fun w => lemma_8 M w
  have key : ∀ t : ℝ, R {j | t ≤ max (z j) (z' j)} + R {j | t ≤ min (z j) (z' j)} ≤
      R {j | t ≤ z j} + R {j | t ≤ z' j} := by
    intro t
    have e1 : {j | t ≤ max (z j) (z' j)} = {j | t ≤ z j} ∪ {j | t ≤ z' j} := by
      ext j; simp [le_max_iff]
    have e2 : {j | t ≤ min (z j) (z' j)} = {j | t ≤ z j} ∩ {j | t ≤ z' j} := by
      ext j; simp [le_min_iff]
    rw [e1, e2, hR]
    simp only
    rw [← ENat.toENNReal_add, ← ENat.toENNReal_add, ENat.toENNReal_le, add_comm]
    exact M.eRk_inter_add_eRk_union_le _ _
  have hE : ENNReal.ofReal (matroidMaxWeight M (fun j => max (z j) (z' j)) +
      matroidMaxWeight M (fun j => min (z j) (z' j))) ≤
      ENNReal.ofReal (matroidMaxWeight M z + matroidMaxWeight M z') := by
    rw [ENNReal.ofReal_add (mw_nonneg _ _) (mw_nonneg _ _),
      ENNReal.ofReal_add (mw_nonneg _ _) (mw_nonneg _ _), h8, h8, h8, h8]
    calc _ ≤ ∫⁻ t in Set.Ioi (0:ℝ), (R {j | t ≤ max (z j) (z' j)} + R {j | t ≤ min (z j) (z' j)}) :=
          le_lintegral_add _ _
      _ ≤ ∫⁻ t in Set.Ioi (0:ℝ), (R {j | t ≤ z j} + R {j | t ≤ z' j}) := lintegral_mono key
      _ = _ := lintegral_add_left (hmeas z) _
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mw_nonneg _ _) (mw_nonneg _ _))).1 hE
variable {F : Type*} [Fintype F] [DecidableEq F] (I : Instance C F)
theorem dist_nonneg (hI : I.Valid) (j : C) (i : F) : 0 ≤ I.dist j i := by
  have h := hI.d_triangle (Sum.inl j) (Sum.inr i) (Sum.inl j)
  rw [hI.d_self, hI.d_comm (Sum.inr i) (Sum.inl j)] at h
  unfold Instance.dist; linarith
theorem connCost_nonneg (hI : I.Valid) (σ : C → F) : 0 ≤ I.connCost σ :=
  Finset.sum_nonneg fun j _ => dist_nonneg I hI j (σ j)
theorem openCost_nonneg (hI : I.Valid) (X : Finset F) : 0 ≤ I.openCost X :=
  Finset.sum_nonneg fun i _ => hI.f_nonneg i
theorem A_eq_of_opt {X : Finset F} {σ : C → F} (h : I.IsOptAssignment X σ) :
    I.A X = ENNReal.ofReal (I.connCost σ) := by
  apply le_antisymm
  · exact iInf₂_le σ h.1
  · exact le_iInf₂ fun σ' h' => ENNReal.ofReal_le_ofReal (h.2 σ' h')
theorem exists_opt {X : Finset F} (hX : I.IsFeasible X) : ∃ σ, I.IsOptAssignment X σ := by
  classical
  obtain ⟨σ0, h0⟩ := hX
  have : Nonempty {σ : C → F // I.IsFeasibleAssignment X σ} := ⟨⟨σ0, h0⟩⟩
  obtain ⟨⟨σ, hσ⟩, hmin⟩ := Finite.exists_min (fun s : {σ : C → F // I.IsFeasibleAssignment X σ} =>
    I.connCost s.1)
  exact ⟨σ, hσ, fun σ' h' => hmin ⟨σ', h'⟩⟩
theorem A_top_of_not_feas {X : Finset F} (hX : ¬ I.IsFeasible X) : I.A X = ⊤ := by
  unfold Instance.A
  exact iInf_eq_top.2 fun σ => iInf_eq_top.2 fun h => absurd ⟨σ, h⟩ hX
theorem feas_of_subset {X Y : Finset F} (hXY : X ⊆ Y) (hX : I.IsFeasible X) : I.IsFeasible Y := by
  obtain ⟨σ, h1, h2⟩ := hX
  refine ⟨σ, fun j => hXY (h1 j), fun i hi => ?_⟩
  by_cases hiX : i ∈ X
  · exact h2 i hiX
  · have : σ ⁻¹' {i} = ∅ := by
      ext j; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h; exact hiX (h ▸ h1 j)
    rw [this]; exact I.M.empty_indep
noncomputable def Ar (X : Finset F) : ℝ := (I.A X).toReal
theorem Ar_eq_of_opt (hI : I.Valid) {X : Finset F} {σ : C → F} (h : I.IsOptAssignment X σ) :
    Ar I X = I.connCost σ := by
  unfold Ar; rw [A_eq_of_opt I h, ENNReal.toReal_ofReal (connCost_nonneg I hI σ)]
noncomputable def Lc (X : Finset F) (p : C → ℝ) : ℝ :=
  ∑ j, p j - ∑ i ∈ X, matroidMaxWeight I.M (fun j => p j - I.dist j i)
theorem weak_dual {X : Finset F} {σ : C → F} (h : I.IsFeasibleAssignment X σ) (p : C → ℝ) :
    Lc I X p ≤ I.connCost σ := by
  classical
  unfold Lc Instance.connCost
  have hfib : ∀ i ∈ X, ∑ j ∈ Finset.univ.filter (fun j => σ j = i), (p j - I.dist j i) ≤
      matroidMaxWeight I.M (fun j => p j - I.dist j i) := by
    intro i hi
    apply mw_ge
    have : ((Finset.univ.filter (fun j => σ j = i) : Finset C) : Set C) = σ ⁻¹' {i} := by
      ext j; simp
    rw [this]; exact h.2 i hi
  have hsum : ∑ i ∈ X, ∑ j ∈ Finset.univ.filter (fun j => σ j = i), (p j - I.dist j i) =
      ∑ j, (p j - I.dist j (σ j)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := X) (g := σ)
      (fun j _ => h.1 j)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.1 hj).2]
  have := Finset.sum_le_sum hfib
  rw [hsum, Finset.sum_sub_distrib] at this
  linarith
theorem Lc_super (X Y : Finset F) (p p' : C → ℝ) :
    Lc I X p + Lc I Y p' ≤ Lc I (X ∪ Y) (fun j => min (p j) (p' j)) +
      Lc I (X ∩ Y) (fun j => max (p j) (p' j)) := by
  unfold Lc
  set g : F → (C → ℝ) → ℝ := fun i q => matroidMaxWeight I.M (fun j => q j - I.dist j i) with hg
  have hmin : ∀ i, g i (fun j => min (p j) (p' j)) ≤ g i p := fun i =>
    mw_mono _ _ _ fun j => by simp only; linarith [min_le_left (p j) (p' j)]
  have hmin' : ∀ i, g i (fun j => min (p j) (p' j)) ≤ g i p' := fun i =>
    mw_mono _ _ _ fun j => by simp only; linarith [min_le_right (p j) (p' j)]
  have hsub : ∀ i, g i (fun j => min (p j) (p' j)) + g i (fun j => max (p j) (p' j)) ≤ g i p + g i p' := by
    intro i
    have := mw_submod I.M (fun j => p j - I.dist j i) (fun j => p' j - I.dist j i)
    have e1 : (fun j => max (p j - I.dist j i) (p' j - I.dist j i)) =
        (fun j => max (p j) (p' j) - I.dist j i) := by funext j; exact max_sub_sub_right _ _ _
    have e2 : (fun j => min (p j - I.dist j i) (p' j - I.dist j i)) =
        (fun j => min (p j) (p' j) - I.dist j i) := by funext j; exact min_sub_sub_right _ _ _
    rw [e1, e2] at this
    simp only [hg]; linarith
  have hpp : ∑ j, min (p j) (p' j) + ∑ j, max (p j) (p' j) = ∑ j, p j + ∑ j, p' j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => min_add_max _ _
  have hind : ∀ (Z : Finset F) (q : C → ℝ), ∑ i ∈ Z, g i q = ∑ i, if i ∈ Z then g i q else 0 := by
    intro Z q; rw [Finset.sum_ite_mem]; simp
  have key : ∑ i ∈ X ∪ Y, g i (fun j => min (p j) (p' j)) + ∑ i ∈ X ∩ Y, g i (fun j => max (p j) (p' j)) ≤
      ∑ i ∈ X, g i p + ∑ i ∈ Y, g i p' := by
    rw [hind, hind, hind X, hind Y, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h0 := mw_nonneg I.M (fun j => max (p j) (p' j) - I.dist j i)
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;>
      simp [hx, hy] <;> linarith [hmin i, hmin' i, hsub i]
  simp only [hg] at key
  linarith
theorem Lc_le_Ar (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) (p : C → ℝ) :
    Lc I X p ≤ Ar I X := by
  obtain ⟨σ, hσ⟩ := exists_opt I hX
  rw [Ar_eq_of_opt I hI hσ]; exact weak_dual I hσ.1 p
noncomputable def At (X : Finset F) : ℝ := ⨆ p : C → ℝ, Lc I X p
theorem bdd (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) : BddAbove (Set.range (Lc I X)) :=
  ⟨Ar I X, by rintro _ ⟨p, rfl⟩; exact Lc_le_Ar I hI hX p⟩
theorem le_At (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) (p : C → ℝ) : Lc I X p ≤ At I X :=
  le_ciSup (bdd I hI hX) p
theorem At_le_Ar (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) : At I X ≤ Ar I X :=
  ciSup_le fun p => Lc_le_Ar I hI hX p
theorem At_eq (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) (h : ∃ p, Ar I X ≤ Lc I X p) :
    At I X = Ar I X := by
  obtain ⟨p, hp⟩ := h
  exact le_antisymm (At_le_Ar I hI hX) (hp.trans (le_At I hI hX p))
theorem At_super (hI : I.Valid) (X Y : Finset F) (h : I.IsFeasible (X ∩ Y)) :
    At I X + At I Y ≤ At I (X ∪ Y) + At I (X ∩ Y) := by
  have hU : I.IsFeasible (X ∪ Y) :=
    feas_of_subset I ((Finset.inter_subset_left (s₁ := X) (s₂ := Y)).trans Finset.subset_union_left) h
  have h1 : ∀ p p', Lc I X p ≤ At I (X ∪ Y) + At I (X ∩ Y) - Lc I Y p' := by
    intro p p'
    have := Lc_super I X Y p p'
    have := le_At I hI hU (fun j => min (p j) (p' j))
    have := le_At I hI h (fun j => max (p j) (p' j))
    linarith
  have h2 : ∀ p', At I X ≤ At I (X ∪ Y) + At I (X ∩ Y) - Lc I Y p' := fun p' =>
    ciSup_le fun p => h1 p p'
  have h3 : At I Y ≤ At I (X ∪ Y) + At I (X ∩ Y) - At I X :=
    ciSup_le fun p' => by have := h2 p'; linarith
  linarith
theorem At_anti (hI : I.Valid) {X Y : Finset F} (hXY : X ⊆ Y) (hX : I.IsFeasible X) :
    At I Y ≤ At I X := by
  apply ciSup_le
  intro p
  refine le_trans ?_ (le_At I hI hX p)
  unfold Lc
  have : ∑ i ∈ X, matroidMaxWeight I.M (fun j => p j - I.dist j i) ≤
      ∑ i ∈ Y, matroidMaxWeight I.M (fun j => p j - I.dist j i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hXY fun i _ _ => mw_nonneg _ _
  linarith
theorem add_chain (hI : I.Valid) (S : Finset F) (hS : I.IsFeasible S) (T : Finset F)
    (hT : ∀ i ∈ T, i ∉ S) :
    At I S - At I (S ∪ T) ≤ ∑ i ∈ T, (At I S - At I (insert i S)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T' haT ih =>
    have ih' := ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
    have haS : a ∉ S := hT a (Finset.mem_insert_self a T')
    have e1 : insert a S ∪ (S ∪ T') = S ∪ insert a T' := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have e2 : insert a S ∩ (S ∪ T') = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · subst h1; exact absurd h2 haS
        · subst h1; exact absurd h2 haT
        · exact h1
        · exact h1
      · intro h; exact ⟨Or.inr h, Or.inl h⟩
    have hsup := At_super I hI (insert a S) (S ∪ T') (by rw [e2]; exact hS)
    rw [e1, e2] at hsup
    rw [Finset.sum_insert haT]
    linarith
theorem del_chain (hI : I.Valid) (S P : Finset F) (hP : I.IsFeasible P) (hPS : P ⊆ S) (T : Finset F)
    (hT : ∀ i ∈ T, i ∈ S ∧ i ∉ P) :
    ∑ i ∈ T, (At I (S.erase i) - At I S) ≤ At I (S \ T) - At I S := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T' haT ih =>
    have ih' := ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
    obtain ⟨haS, haP⟩ := hT a (Finset.mem_insert_self a T')
    have e1 : S.erase a ∪ (S \ T') = S := by
      ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hx : x = a
        · subst hx; exact Or.inr ⟨h, haT⟩
        · exact Or.inl ⟨hx, h⟩
    have e2 : S.erase a ∩ (S \ T') = S \ insert a T' := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
      tauto
    have hfe : I.IsFeasible (S \ insert a T') := by
      apply feas_of_subset I _ hP
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      refine ⟨hPS hx, ?_⟩
      rintro (h | h)
      · subst h; exact haP hx
      · exact (hT x (Finset.mem_insert_of_mem h)).2 hx
    have hsup := At_super I hI (S.erase a) (S \ T') (by rw [e2]; exact hfe)
    rw [e1, e2] at hsup
    rw [Finset.sum_insert haT]
    linarith
theorem openCost_mono_card (hI : I.Valid) (hU : I.IsUniform) {X Y : Finset F} (h : X.card ≤ Y.card) :
    I.openCost X ≤ I.openCost Y := by
  rcases isEmpty_or_nonempty F with hF | ⟨⟨i0⟩⟩
  · rw [Finset.eq_empty_of_isEmpty X, Finset.eq_empty_of_isEmpty Y]
  · unfold Instance.openCost
    rw [Finset.sum_congr rfl (fun i _ => hU i i0), Finset.sum_congr rfl (fun i _ => hU i i0)]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hI.f_nonneg i0)
theorem exists_P (hI : I.Valid) (S O : Finset F) (σO : C → F) (hσO : I.IsOptAssignment O σO)
    (hS : I.IsFeasible S) :
    ∃ P : Finset F, P ⊆ S ∧ I.IsFeasible P ∧ I.A P ≤ I.A S + 2 * I.A O ∧ P.card ≤ O.card := by
  classical
  obtain ⟨μ, hμ⟩ : ∃ μ : F → F, I.IsSection21Injection O S μ := by
    by_cases hlt : O.card < S.card
    · obtain ⟨μ, h1, h2⟩ := lemma_12 I hI O S hlt
      exact ⟨μ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨id, fun h => absurd h hlt⟩
  obtain ⟨σ0, h0⟩ := hS
  have : Nonempty {π : C → F // I.IsFeasibleAssignment S π} := ⟨⟨σ0, h0⟩⟩
  obtain ⟨⟨π1, hπ1⟩, hmin1⟩ := Finite.exists_min (fun s : {π : C → F // I.IsFeasibleAssignment S π} =>
    I.W σO s.1)
  have hW1 : I.IsWMin S σO π1 := ⟨hπ1, fun π' h' => hmin1 ⟨π', h'⟩⟩
  have : Nonempty {π : C → F // I.IsWMin S σO π} := ⟨⟨π1, hW1⟩⟩
  obtain ⟨⟨π, hπ⟩, hmin⟩ := Finite.exists_min (fun s : {π : C → F // I.IsWMin S σO π} =>
    outsideCount O μ s.1)
  have hTB : I.IsTieBrokenWMin S O σO μ π := ⟨hπ, fun _ π' h' => hmin ⟨π', h'⟩⟩
  refine ⟨assignImage π, ?_, ?_, lemma_9 I hI S O σO π hσO hπ, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
    exact hπ.1.1 j
  · refine ⟨π, fun j => Finset.mem_image_of_mem π (Finset.mem_univ j), fun i _ => ?_⟩
    by_cases hiS : i ∈ S
    · exact hπ.1.2 i hiS
    · have : π ⁻¹' {i} = ∅ := by
        ext j; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h; exact hiS (h ▸ hπ.1.1 j)
      rw [this]; exact I.M.empty_indep
  · by_cases hlt : O.card < S.card
    · exact (Finset.card_le_card (lemma_14 I hI S O σO μ π hσO hlt hμ hTB)).trans Finset.card_image_le
    · push Not at hlt
      refine le_trans (Finset.card_le_card ?_) hlt
      intro i hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
      exact hπ.1.1 j
theorem symmDiff_not_mem {S : Finset F} {i : F} (h : i ∉ S) : symmDiff S {i} = insert i S := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inr h1
    · exact Or.inl h1
  · rintro (h1 | h1)
    · subst h1; exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨h1, fun e => h (e ▸ h1)⟩
theorem symmDiff_mem {S : Finset F} {i : F} (h : i ∈ S) : symmDiff S {i} = S.erase i := by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h2, h1⟩
    · subst h1; exact absurd h h2
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨h2, h1⟩
end FacilityIncompatibilities.UniformMatroid.LS.AN
namespace FacilityIncompatibilities.UniformMatroid.LS
open AN in
theorem approx_analysis {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F]
    (I : Instance C F) (hI : I.Valid) (hU : I.IsUniform) (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (S : Finset F) (σ : C → F) (hσ : I.IsOptAssignment S σ)
    (hdualS : ∃ p : C → ℝ,
      I.connCost σ ≤ ∑ j, p j - ∑ i ∈ S, matroidMaxWeight I.M (fun j => p j - I.dist j i))
    (hloc : ∀ i : F, I.IsFeasible (symmDiff S {i}) →
      (∃ p : C → ℝ, (I.A (symmDiff S {i})).toReal ≤
        ∑ j, p j - ∑ i' ∈ symmDiff S {i}, matroidMaxWeight I.M (fun j => p j - I.dist j i')) ∧
      (1 - δ) * (I.connCost σ + κ * I.openCost S) ≤
        (I.A (symmDiff S {i})).toReal + κ * I.openCost (symmDiff S {i})) :
    (1 - δ * (Fintype.card F) * (1 + 1 / κ) * max 1 κ) * I.solCost S σ ≤
      max (1 + 2 / κ) (1 + κ) * I.OPT.toReal := by
  classical
  have hS : I.IsFeasible S := ⟨σ, hσ.1⟩
  set CS := I.connCost σ with hCS
  set FS := I.openCost S with hFS
  set Φ := CS + κ * FS with hΦ
  have hCS0 : 0 ≤ CS := connCost_nonneg I hI σ
  have hFS0 : 0 ≤ FS := openCost_nonneg I hI S
  have hΦ0 : 0 ≤ Φ := by positivity
  have hArS : Ar I S = CS := Ar_eq_of_opt I hI hσ
  have hAtS : At I S = CS := by
    rw [At_eq I hI hS (by rw [hArS]; exact hdualS)]; exact hArS
  obtain ⟨O, hO⟩ := Finite.exists_min (fun X : Finset F => I.cost X)
  have hOPT : I.OPT = I.cost O := le_antisymm (iInf_le _ O) (le_iInf hO)
  have hcostS : I.cost S ≠ ⊤ := by
    unfold Instance.cost; rw [A_eq_of_opt I hσ]; exact ENNReal.add_ne_top.2 ⟨by simp, by simp⟩
  have hcostO : I.cost O ≠ ⊤ := ne_top_of_le_ne_top hcostS (hO S)
  have hOf : I.IsFeasible O := by
    by_contra hn
    apply hcostO; unfold Instance.cost; rw [A_top_of_not_feas I hn]; simp
  obtain ⟨σO, hσO⟩ := exists_opt I hOf
  set Cs := I.connCost σO with hCs
  set Fs := I.openCost O with hFs
  have hCs0 : 0 ≤ Cs := connCost_nonneg I hI σO
  have hFs0 : 0 ≤ Fs := openCost_nonneg I hI O
  have hArO : Ar I O = Cs := Ar_eq_of_opt I hI hσO
  have hOPTr : I.OPT.toReal = Cs + Fs := by
    rw [hOPT]; unfold Instance.cost; rw [A_eq_of_opt I hσO, ← ENNReal.ofReal_add hFs0 hCs0,
      ENNReal.toReal_ofReal (by positivity)]; ring
  set m : ℝ := (Fintype.card F : ℝ) with hm
  have hcard : ∀ T : Finset F, (T.card : ℝ) ≤ m := fun T => by
    rw [hm]; exact_mod_cast Finset.card_le_univ T
  have hadd1 : ∀ i ∈ O \ S, At I S - At I (insert i S) ≤ κ * I.f i + δ * Φ := by
    intro i hi
    have hiS : i ∉ S := (Finset.mem_sdiff.1 hi).2
    have hfe : I.IsFeasible (insert i S) := feas_of_subset I (Finset.subset_insert i S) hS
    have h := hloc i (by rw [symmDiff_not_mem hiS]; exact hfe)
    rw [symmDiff_not_mem hiS] at h
    have hAt : At I (insert i S) = Ar I (insert i S) := At_eq I hI hfe h.1
    have hoc : I.openCost (insert i S) = I.f i + FS := by
      rw [hFS]; unfold Instance.openCost; rw [Finset.sum_insert hiS]
    have h2 : (1 - δ) * Φ ≤ Ar I (insert i S) + κ * (I.f i + FS) := by
      rw [← hoc]; exact h.2
    rw [hAtS, hAt]
    have : (1 - δ) * Φ = Φ - δ * Φ := by ring
    linarith
  have hadd := add_chain I hI S hS (O \ S) (fun i hi => (Finset.mem_sdiff.1 hi).2)
  have hSO : S ∪ (O \ S) = S ∪ O := Finset.union_sdiff_self_eq_union
  rw [hSO] at hadd
  have hsum1 := Finset.sum_le_sum hadd1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum1
  have hAtSO : At I (S ∪ O) ≤ Cs := by
    rw [← hArO]
    exact (At_anti I hI Finset.subset_union_right hOf).trans (At_le_Ar I hI hOf)
  have hFOS : ∑ i ∈ O \ S, I.f i ≤ Fs :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun i _ _ => hI.f_nonneg i
  have hcOS := hcard (O \ S)
  have hC : CS ≤ Cs + κ * Fs + m * δ * Φ := by
    have h1 : κ * ∑ i ∈ O \ S, I.f i ≤ κ * Fs := mul_le_mul_of_nonneg_left hFOS hκ.le
    have h2 : ((O \ S).card : ℝ) * (δ * Φ) ≤ m * (δ * Φ) :=
      mul_le_mul_of_nonneg_right hcOS (by positivity)
    linarith
  obtain ⟨P, hPS, hPf, hAP, hPO⟩ := exists_P I hI S O σO hσO hS
  have hArP : Ar I P ≤ CS + 2 * Cs := by
    have hfin : I.A S + 2 * I.A O ≠ ⊤ := by
      rw [A_eq_of_opt I hσ, A_eq_of_opt I hσO]
      exact ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) (by simp)⟩
    have := ENNReal.toReal_mono hfin hAP
    rw [ENNReal.toReal_add (by rw [A_eq_of_opt I hσ]; simp)
      (ENNReal.mul_ne_top (by simp) (by rw [A_eq_of_opt I hσO]; simp)), ENNReal.toReal_mul] at this
    unfold Ar; rw [← hArS, ← hArO]; unfold Ar; simpa using this
  have hdel1 : ∀ i ∈ S \ P, κ * I.f i ≤ At I (S.erase i) - At I S + δ * Φ := by
    intro i hi
    obtain ⟨hiS, hiP⟩ := Finset.mem_sdiff.1 hi
    have hfe : I.IsFeasible (S.erase i) := by
      apply feas_of_subset I _ hPf
      intro x hx; exact Finset.mem_erase.2 ⟨fun e => hiP (e ▸ hx), hPS hx⟩
    have h := hloc i (by rw [symmDiff_mem hiS]; exact hfe)
    rw [symmDiff_mem hiS] at h
    have hAt : At I (S.erase i) = Ar I (S.erase i) := At_eq I hI hfe h.1
    have hoc : I.openCost (S.erase i) = FS - I.f i := by
      rw [hFS]; unfold Instance.openCost; rw [Finset.sum_erase_eq_sub hiS]
    have h2 : (1 - δ) * Φ ≤ Ar I (S.erase i) + κ * (FS - I.f i) := by
      rw [← hoc]; exact h.2
    rw [hAtS, hAt]
    have : (1 - δ) * Φ = Φ - δ * Φ := by ring
    linarith
  have hdel := del_chain I hI S P hPf hPS (S \ P) (fun i hi => Finset.mem_sdiff.1 hi)
  rw [Finset.sdiff_sdiff_eq_self hPS] at hdel
  have hsum2 := Finset.sum_le_sum hdel1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum2
  have hAtP : At I P ≤ CS + 2 * Cs := (At_le_Ar I hI hPf).trans hArP
  have hcSP := hcard (S \ P)
  have hD : κ * ∑ i ∈ S \ P, I.f i ≤ 2 * Cs + m * δ * Φ := by
    have h2 : ((S \ P).card : ℝ) * (δ * Φ) ≤ m * (δ * Φ) :=
      mul_le_mul_of_nonneg_right hcSP (by positivity)
    linarith
  have hFP : I.openCost P ≤ Fs := openCost_mono_card I hI hU hPO
  have hsplit : FS = ∑ i ∈ S \ P, I.f i + I.openCost P := by
    rw [hFS]; unfold Instance.openCost; rw [Finset.sum_sdiff hPS]
  set x := ∑ i ∈ S \ P, I.f i with hx
  have hx' : x ≤ 2 / κ * Cs + 1 / κ * (m * δ * Φ) := by
    have : x ≤ (2 * Cs + m * δ * Φ) / κ := by rw [le_div_iff₀ hκ]; linarith
    calc x ≤ (2 * Cs + m * δ * Φ) / κ := this
      _ = 2 / κ * Cs + 1 / κ * (m * δ * Φ) := by field_simp
  have hsol : I.solCost S σ = FS + CS := rfl
  have hmax1 : (1:ℝ) ≤ max 1 κ := le_max_left _ _
  have hmaxk : κ ≤ max 1 κ := le_max_right _ _
  have hΦle : Φ ≤ max 1 κ * (FS + CS) := by
    have a1 := mul_le_mul_of_nonneg_right hmax1 hCS0
    have a2 := mul_le_mul_of_nonneg_right hmaxk hFS0
    rw [hΦ]; linarith
  have hρ : (1 + 2 / κ) * Cs + (1 + κ) * Fs ≤ max (1 + 2 / κ) (1 + κ) * (Cs + Fs) := by
    have a1 := mul_le_mul_of_nonneg_right (le_max_left (1 + 2 / κ) (1 + κ)) hCs0
    have a2 := mul_le_mul_of_nonneg_right (le_max_right (1 + 2 / κ) (1 + κ)) hFs0
    linarith
  have htot : FS + CS ≤ (1 + 2 / κ) * Cs + (1 + κ) * Fs + (δ * m * (1 + 1 / κ)) * Φ := by
    have e : (δ * m * (1 + 1 / κ)) * Φ = m * δ * Φ + 1 / κ * (m * δ * Φ) := by ring
    rw [e, hsplit]; linarith
  have hc0 : 0 ≤ δ * m * (1 + 1 / κ) := by positivity
  have hcΦ := mul_le_mul_of_nonneg_left hΦle hc0
  rw [hsol, hOPTr]
  have e2 : (1 - δ * m * (1 + 1 / κ) * max 1 κ) * (FS + CS) =
      (FS + CS) - δ * m * (1 + 1 / κ) * (max 1 κ * (FS + CS)) := by ring
  rw [e2]
  linarith
end FacilityIncompatibilities.UniformMatroid.LS
open scoped ENNReal
open FacilityIncompatibilities.UniformMatroid
open FacilityIncompatibilities.UniformMatroid FacilityIncompatibilities.UniformMatroid.LS
theorem solution {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F]
    (I : Instance C F) (hI : I.Valid) (hU : I.IsUniform) (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (S : Finset F) (σ : C → F) (hσ : I.IsOptAssignment S σ)
    (hdualS : ∃ p : C → ℝ,
      I.connCost σ ≤ ∑ j, p j - ∑ i ∈ S, matroidMaxWeight I.M (fun j => p j - I.dist j i))
    (hloc : ∀ i : F, I.IsFeasible (symmDiff S {i}) →
      (∃ p : C → ℝ, (I.A (symmDiff S {i})).toReal ≤
        ∑ j, p j - ∑ i' ∈ symmDiff S {i}, matroidMaxWeight I.M (fun j => p j - I.dist j i')) ∧
      (1 - δ) * (I.connCost σ + κ * I.openCost S) ≤
        (I.A (symmDiff S {i})).toReal + κ * I.openCost (symmDiff S {i})) :
    (1 - δ * (Fintype.card F) * (1 + 1 / κ) * max 1 κ) * I.solCost S σ ≤
      max (1 + 2 / κ) (1 + κ) * I.OPT.toReal := by
  apply FacilityIncompatibilities.UniformMatroid.LS.approx_analysis <;> assumption
