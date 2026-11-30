-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:52:19.205204+00:00
-- url     : https://prove2.me/submissions/c9577d0d-0709-46e7-a8db-f7679b801676

import Theorems.hex_1c.hex_aa.Thm_FacilityIncompatibilities_UniformMatroid_lemma_7
import Theorems.hex_fe.hex_ad.Thm_FacilityIncompatibilities_UniformMatroid_lemma_8
set_option autoImplicit false

open scoped ENNReal

namespace FacilityIncompatibilities.UniformMatroid.MS4L6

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

/-- Real value of `A`. -/
noncomputable def Ar (X : Finset F) : ℝ := (I.A X).toReal

theorem Ar_eq_of_opt (hI : I.Valid) {X : Finset F} {σ : C → F} (h : I.IsOptAssignment X σ) :
    Ar I X = I.connCost σ := by
  unfold Ar; rw [A_eq_of_opt I h, ENNReal.toReal_ofReal (connCost_nonneg I hI σ)]

/-- The dual objective. -/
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

/-- `Ã(X) = sup_p L_X(p)`. -/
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


theorem A_ne_top (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) : I.A X ≠ ⊤ := by
  obtain ⟨σ, hσ⟩ := exists_opt I hX
  rw [A_eq_of_opt I hσ]; exact ENNReal.ofReal_ne_top

theorem A_eq_ofReal (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) :
    I.A X = ENNReal.ofReal (Ar I X) := by
  unfold Ar; rw [ENNReal.ofReal_toReal (A_ne_top I hI hX)]

theorem Ar_nonneg (X : Finset F) : 0 ≤ Ar I X := ENNReal.toReal_nonneg

theorem At_eq_Ar (hI : I.Valid) {X : Finset F} (hX : I.IsFeasible X) : At I X = Ar I X := by
  apply At_eq I hI hX
  obtain ⟨⟨p, hp⟩, _⟩ := lemma_7 I hI X hX
  exact ⟨p, le_of_eq hp.symm⟩

theorem main (hI : I.Valid) (X Y : Finset F) :
    I.A X + I.A Y ≤ I.A (X ∪ Y) + I.A (X ∩ Y) := by
  by_cases h : I.IsFeasible (X ∩ Y)
  · have hX : I.IsFeasible X := feas_of_subset I Finset.inter_subset_left h
    have hY : I.IsFeasible Y := feas_of_subset I Finset.inter_subset_right h
    have hU : I.IsFeasible (X ∪ Y) := feas_of_subset I Finset.subset_union_left hX
    have hs := At_super I hI X Y h
    rw [At_eq_Ar I hI hX, At_eq_Ar I hI hY, At_eq_Ar I hI hU, At_eq_Ar I hI h] at hs
    rw [A_eq_ofReal I hI hX, A_eq_ofReal I hI hY, A_eq_ofReal I hI hU, A_eq_ofReal I hI h,
      ← ENNReal.ofReal_add (Ar_nonneg I _) (Ar_nonneg I _),
      ← ENNReal.ofReal_add (Ar_nonneg I _) (Ar_nonneg I _)]
    exact ENNReal.ofReal_le_ofReal hs
  · rw [A_top_of_not_feas I h]; simp

end FacilityIncompatibilities.UniformMatroid.MS4L6

open FacilityIncompatibilities.UniformMatroid in
theorem solution {C F : Type*} [Fintype C] [Fintype F] [DecidableEq F] (I : Instance C F)
    (hI : I.Valid) (X Y : Finset F) :
    I.A X + I.A Y ≤ I.A (X ∪ Y) + I.A (X ∩ Y) :=
  FacilityIncompatibilities.UniformMatroid.MS4L6.main I hI X Y
