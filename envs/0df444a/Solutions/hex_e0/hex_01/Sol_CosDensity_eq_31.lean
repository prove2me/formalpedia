-- Prove2me | solution 1 for CosDensity.eq_31
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:26:03.374807+00:00
-- url     : https://prove2.me/submissions/4c5282e5-55c0-4943-94e1-ecabae46328d

import Definitions.hex_28.hex_dd.Def_CosDensity_Stream
import Definitions.hex_fc.hex_84.Def_CosDensity_HardInstance
import Theorems.hex_4a.hex_e2.Thm_CosDensity_lemma_8_3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module

open scoped RealInnerProductSpace
open CosDensity

private theorem cos_sum_flatMap {α E : Type*} [AddCommMonoid E]
    (L : List α) (f : α → List E) :
    (L.flatMap f).sum = (L.map fun i => (f i).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

private theorem cos_sum_range_flatMap {E : Type*} [AddCommMonoid E]
    (n : ℕ) (f : ℕ → List E) :
    ((List.range n).flatMap f).sum = ∑ j ∈ Finset.range n, (f j).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, ih, Finset.sum_range_succ]

private theorem cos_selected_weight (p : ℕ) (b : Bool) (f : ℕ → ℝ)
    (hf : ∑ j ∈ Finset.range (p + 1), coef p j * f j = 0) :
    (∑ j ∈ Finset.range (p + 1),
      if decide (Even (p - j)) = b then (p.choose j : ℝ) * f j else 0) =
    ∑ j ∈ (Finset.range (p + 1)).filter (fun j => Even (p - j)), coef p j * f j := by
  classical
  have hdiff :
      (∑ j ∈ Finset.range (p + 1),
        if Even (p - j) then (p.choose j : ℝ) * f j else 0) -
      (∑ j ∈ Finset.range (p + 1),
        if Even (p - j) then 0 else (p.choose j : ℝ) * f j) = 0 := by
    calc
      _ = ∑ j ∈ Finset.range (p + 1), coef p j * f j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases he : Even (p - j)
        · simp [he, coef, he.neg_one_pow]
        · have ho : Odd (p - j) := Nat.not_even_iff_odd.mp he
          simp [he, coef, ho.neg_one_pow]
      _ = 0 := hf
  have heq := sub_eq_zero.mp hdiff
  rw [Finset.sum_filter]
  calc
    _ = ∑ j ∈ Finset.range (p + 1),
        if Even (p - j) then (p.choose j : ℝ) * f j else 0 := by
      cases b with
      | false =>
          calc
            _ = ∑ j ∈ Finset.range (p + 1),
                if Even (p - j) then 0 else (p.choose j : ℝ) * f j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              by_cases he : Even (p - j) <;> simp [he]
            _ = _ := heq.symm
      | true =>
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases he : Even (p - j) <;> simp [he]
    _ = ∑ j ∈ Finset.range (p + 1),
        if Even (p - j) then coef p j * f j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases he : Even (p - j)
      · simp [he, coef, he.neg_one_pow]
      · simp [he]

private theorem cos_gadget_sum {N m : ℕ} (p : ℕ) (hp : 2 < p)
    (a : Fin N → EuclideanSpace ℝ (Fin m)) (χ : Fin N → Fin m)
    (b : Bool) (i : Fin N) :
    (gadget p a χ b i).sum = gammaP p • codeVec (a i) + betaP p • anchorVec (χ i) := by
  classical
  have hz0 : ∑ j ∈ Finset.range (p + 1), coef p j * (1 : ℝ) = 0 := by
    simpa using (CosDensity.lemma_8_3 p hp 0 0).1 0 (by omega)
  have hz1 : ∑ j ∈ Finset.range (p + 1), coef p j * level p j = 0 := by
    simpa using (CosDensity.lemma_8_3 p hp 0 1).1 1 (by omega)
  have hpair (j : ℕ) :
      (List.replicate (p.choose j) (gadgetVec p a χ i j true) ++
        List.replicate (p.choose j) (gadgetVec p a χ i j false)).sum =
      (2 * (p.choose j : ℝ) * level p j) • codeVec (a i) +
        (2 * lam * (p.choose j : ℝ)) • anchorVec (χ i) := by
    simp only [List.sum_append, List.sum_replicate, ← Nat.cast_smul_eq_nsmul ℝ]
    simp [gadgetVec, signR] <;> module
  calc
    _ = ∑ j ∈ Finset.range (p + 1),
        ((2 * (if decide (Even (p - j)) = b then (p.choose j : ℝ) * level p j else 0)) •
          codeVec (a i) +
        (2 * lam * (if decide (Even (p - j)) = b then (p.choose j : ℝ) * (1 : ℝ) else 0)) •
          anchorVec (χ i)) := by
      rw [gadget, cos_sum_range_flatMap]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : decide (Even (p - j)) = b
      · simp only [if_pos hj, hpair, mul_one]
        congr 1 <;> congr 1 <;> ring
      · simp [hj]
    _ = (2 * ∑ j ∈ Finset.range (p + 1),
          if decide (Even (p - j)) = b then (p.choose j : ℝ) * level p j else 0) •
          codeVec (a i) +
        (2 * lam * ∑ j ∈ Finset.range (p + 1),
          if decide (Even (p - j)) = b then (p.choose j : ℝ) * (1 : ℝ) else 0) •
          anchorVec (χ i) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum]
    _ = gammaP p • codeVec (a i) + betaP p • anchorVec (χ i) := by
      rw [cos_selected_weight p b (level p) hz1, cos_selected_weight p b (fun _ => 1) hz0]
      simp only [gammaP, betaP, mul_one]

theorem solution {N m : ℕ} (p : ℕ) (hp : 2 < p)
    (a : Fin N → EuclideanSpace ℝ (Fin m)) (χ : Fin N → Fin m) (z : Fin N → Bool) :
    (alicePrefix p a χ z).sum =
        gammaP p • ∑ i, codeVec (a i) + betaP p • ∑ i, anchorVec (χ i) ∧
    ∀ c : Fin m, ⟪balVec c, (alicePrefix p a χ z).sum⟫ = 0 := by
  classical
  have hsum : (alicePrefix p a χ z).sum =
      gammaP p • ∑ i, codeVec (a i) + betaP p • ∑ i, anchorVec (χ i) := by
    rw [alicePrefix, cos_sum_flatMap, ← Fin.sum_univ_def]
    simp_rw [cos_gadget_sum p hp]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  refine ⟨hsum, ?_⟩
  intro c
  have hcode (x : EuclideanSpace ℝ (Fin m)) : ⟪balVec c, codeVec x⟫ = 0 := by
    simp [balVec, codeVec, EuclideanSpace.inner_single_left]
  have hanchor (d : Fin m) : ⟪balVec c, anchorVec d⟫ = 0 := by
    simp [balVec, anchorVec, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
  simp [hsum, inner_add_right, inner_smul_right, inner_sum, hcode, hanchor]

#print axioms solution
