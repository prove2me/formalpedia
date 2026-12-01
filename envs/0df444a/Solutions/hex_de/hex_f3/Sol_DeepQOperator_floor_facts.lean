-- Prove2me | solution 1 for DeepQOperator.floor_facts
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:37:47.969798+00:00
-- url     : https://prove2.me/submissions/fe1dcc0f-a476-4dd9-a305-9cd292844c66

import Mathlib
import Definitions.hex_a6.hex_45.Def_DeepQOperator_Family

open Finset

namespace Sol_DQ_floor_facts
open DeepQOperator

lemma walsh_abs (r i : ℕ) (v : Fin (2 ^ r)) : |walsh r i v| = 1 := by
  unfold walsh; simp

lemma fold_eq {ι : Type*} [DecidableEq ι] (s t : Finset ι) (b : ℝ) (f : ι → ℝ) (hst : s ⊆ t)
    (h : ∀ x ∈ t, x ∉ s → f x ≤ b) : s.fold max b f = t.fold max b f := by
  apply le_antisymm
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun x hx => ?_⟩
    exact (Finset.le_fold_max _).mpr (Or.inr ⟨x, hst hx, le_rfl⟩)
  · rw [Finset.fold_max_le]
    refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), fun x hx => ?_⟩
    by_cases hxs : x ∈ s
    · exact (Finset.le_fold_max _).mpr (Or.inr ⟨x, hxs, le_rfl⟩)
    · exact (Finset.le_fold_max _).mpr (Or.inl (h x hx hxs))

lemma floor_le_fold {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) : b ≤ s.fold max b f :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)

lemma f_le_fold {ι : Type*} (s : Finset ι) (b : ℝ) (f : ι → ℝ) (x : ι) (hx : x ∈ s) :
    f x ≤ s.fold max b f :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨x, hx, le_rfl⟩)

lemma b_bound (m : ℕ) (i : Fin m) (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) :
    |bScore m i θ| ≤ 1 / 2 := by
  have hN : (0 : ℝ) < (nn m : ℝ) := by positivity
  unfold bScore
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (nn m : ℝ)), div_le_iff₀ (by positivity)]
  calc |∑ v : Addr m, walsh (rr m) i v * θ (Sum.inl v)|
      ≤ ∑ v : Addr m, |walsh (rr m) i v * θ (Sum.inl v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Addr m, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro v _
        rw [abs_mul, walsh_abs, one_mul, abs_le]
        exact ⟨(hθ.1 v).1, (hθ.1 v).2⟩
    _ = 1 / 2 * (2 * (nn m : ℝ)) := by simp

lemma coef (m : ℕ) (i : Fin m) : ∑ c : Coord m, |(siteB m i).1 c| = 1 / 2 := by
  have hN : (0 : ℝ) < (nn m : ℝ) := by positivity
  rw [Fintype.sum_sum_type]
  simp only [siteB, Sum.elim_inl, Sum.elim_inr, abs_zero, Finset.sum_const_zero, add_zero,
    abs_div, walsh_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * (nn m : ℝ))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp


end Sol_DQ_floor_facts

open Finset in
open DeepQOperator Sol_DQ_floor_facts in
theorem solution (m : ℕ) (hm : 2 ≤ m) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (θ : Coord m → ℝ) (hθ : θ ∈ Pcb m) :
    (∀ i : Fin m, bScore m i θ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
      ∑ c : Coord m, |(siteB m i).1 c| = 1 / 2) ∧
    0 ≤ rowA m θ - rowB m θ ∧ rowA m θ - rowB m θ ≤ 1 / 16 ∧
    |contrast m γ θ| ≤ γ / 32 ∧
    (∀ i : Fin m, bScore m i θ ≤ 3 / 16 → bScore m i θ + θ (Sum.inr i) / 16 ≤ 1 / 4) ∧
    (∀ J : Finset (Fin m), (∀ i, 3 / 16 < bScore m i θ → i ∈ J) →
      rowAOn m J θ = rowA m θ ∧ rowBOn m J θ = rowB m θ) := by

  have hz : ∀ i : Fin m, 0 ≤ θ (Sum.inr i) ∧ θ (Sum.inr i) ≤ 1 := fun i => hθ.2 i
  have hBA : rowB m θ ≤ rowA m θ := by
    unfold rowA rowB rowAOn rowBOn
    rw [Finset.fold_max_le]
    refine ⟨floor_le_fold _ _ _, fun i hi => le_trans ?_ (f_le_fold _ _ _ i hi)⟩
    linarith [(hz i).1]
  have hAB : rowA m θ ≤ rowB m θ + 1 / 16 := by
    unfold rowA rowB rowAOn rowBOn
    rw [Finset.fold_max_le]
    have h0 := floor_le_fold (Finset.univ : Finset (Fin m)) (1 / 4 : ℝ) (fun i => bScore m i θ)
    refine ⟨by linarith, fun i hi => ?_⟩
    have := f_le_fold (Finset.univ : Finset (Fin m)) (1 / 4 : ℝ) (fun i => bScore m i θ) i hi

    linarith [(hz i).2]
  have hcon : contrast m γ θ = γ * (rowA m θ - rowB m θ) - γ / 32 := by
    simp [contrast, tPlus, tMinus, bellmanScore, rows, Fin.sum_univ_three]; ring
  refine ⟨fun i => ⟨by have := abs_le.mp (b_bound m i θ hθ); constructor <;> linarith [this.1, this.2], coef m i⟩, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hcon, abs_le]
    constructor <;> nlinarith
  · intro i hi; linarith [(hz i).2]
  · intro J hJ
    have hout : ∀ i, i ∉ J → bScore m i θ ≤ 3 / 16 := fun i hi => by
      by_contra h; exact hi (hJ i (lt_of_not_ge h))
    constructor
    · apply fold_eq _ _ _ _ (Finset.subset_univ J)
      intro x _ hx; have := hout x hx; linarith [(hz x).2]
    · apply fold_eq _ _ _ _ (Finset.subset_univ J)
      intro x _ hx; have := hout x hx; linarith
