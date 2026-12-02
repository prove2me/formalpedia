-- Prove2me | solution 1 for ShapeSOS.ConvexConsistency.geometric_psd
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:46:40.319453+00:00
-- url     : https://prove2.me/submissions/09403fd3-2dbc-4d0d-8f01-75d79ef3e5c0

import Definitions.hex_ce.hex_b4.Def_ShapeSOS_ConvexConsistency_Algebra

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators Topology MeasureTheory

private def a179_stepGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 2 = j.val ∨ j.val + 2 = i.val
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by intro i h; rcases h with h | h <;> omega⟩

private instance a179_stepGraph_decidable (n : ℕ) : DecidableRel (a179_stepGraph n).Adj :=
  fun i j => inferInstanceAs (Decidable (i.val+2=j.val ∨ j.val+2=i.val))

private theorem a179_step_degree (n : ℕ) (i : Fin n) :
    ((a179_stepGraph n).degree i : ℝ) ≤
      if i.val < 2 ∨ n ≤ i.val + 2 then 1 else 2 := by
  classical
  have hadj (j : Fin n) : j ∈ (a179_stepGraph n).neighborFinset i ↔
      i.val + 2 = j.val ∨ j.val + 2 = i.val := by
    rw [SimpleGraph.mem_neighborFinset]
    rfl
  split_ifs with hi
  · have hcard : ((a179_stepGraph n).neighborFinset i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      apply Fin.ext
      have ha' := (hadj a).mp ha
      have hb' := (hadj b).mp hb
      have hna := a.isLt
      have hnb := b.isLt
      omega
    exact_mod_cast hcard
  · have hcard : ((a179_stepGraph n).neighborFinset i).card ≤ 2 := by
      calc
        _ ≤ (Finset.univ : Finset Bool).card := by
          apply Finset.card_le_card_of_injOn (fun j : Fin n => decide (i.val+2=j.val))
          · intro a ha
            exact Finset.mem_univ _
          · intro a ha b hb heq
            apply Fin.ext
            have ha' := (hadj a).mp ha
            have hb' := (hadj b).mp hb
            by_cases hia : i.val+2=a.val <;> by_cases hib : i.val+2=b.val
            · omega
            · simp [hia, hib] at heq
              omega
            · simp [hia, hib] at heq
              omega
            · omega
        _ = 2 := by decide
    exact_mod_cast hcard

private theorem a179_step_matrix_psd (n : ℕ) :
    Matrix.PosSemidef (fun i j : Fin n =>
      if i = j then (if i.val < 2 ∨ n ≤ i.val + 2 then (1:ℝ) else 2)
      else if i.val+2=j.val ∨ j.val+2=i.val then -1 else 0) := by
  classical
  let b : Fin n → ℝ := fun i => if i.val < 2 ∨ n ≤ i.val+2 then 1 else 2
  let B : Matrix (Fin n) (Fin n) ℝ := (a179_stepGraph n).lapMatrix ℝ +
    Matrix.diagonal (fun i => b i - ((a179_stepGraph n).degree i : ℝ))
  have hB : B.PosSemidef := (SimpleGraph.posSemidef_lapMatrix ℝ (a179_stepGraph n)).add
    (Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (a179_step_degree n i)))
  have heq : B = (fun i j : Fin n =>
      if i=j then b i else if i.val+2=j.val ∨ j.val+2=i.val then -1 else 0) := by
    ext i j
    by_cases hij : i=j
    · subst j
      have hself : ¬ (i.val+2=i.val ∨ i.val+2=i.val) := by omega
      simp [B, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.diagonal_apply, a179_stepGraph, hself]
    · simp only [B, Matrix.add_apply, Matrix.sub_apply, SimpleGraph.lapMatrix,
        SimpleGraph.degMatrix, Matrix.diagonal_apply, if_neg hij, zero_add,
        SimpleGraph.adjMatrix, a179_stepGraph]
      split_ifs <;> simp_all
  rw [heq] at hB
  exact hB

open ShapeSOS.ConvexConsistency

private noncomputable def a179_geoWeight (n : ℕ) (first last : ℝ) (i : Fin n) : ℝ :=
  Real.sqrt first * Real.rpow (last/first) ((i.val : ℝ)/(2*((n : ℝ)-1)))

private theorem a179_geometric_entry (n : ℕ) (hn : 2 ≤ n) (first last : ℝ)
    (hf : 0 < first) (i : Fin n) :
    geometricEntries n first last i = first * Real.rpow (last/first) ((i.val : ℝ)/((n:ℝ)-1)) := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n:ℝ)-1 ≠ 0 := by linarith
  have hf0 : first ≠ 0 := ne_of_gt hf
  unfold geometricEntries
  split_ifs with hi0 hilast
  · simp [hi0]
  · have hiR : (i.val:ℝ)+1 = n := by exact_mod_cast hilast
    have he : (i.val:ℝ)/((n:ℝ)-1) = 1 := by
      apply (div_eq_one_iff_eq hd).2
      linarith
    rw [he]
    simp only [Real.rpow_eq_pow, Real.rpow_one]
    field_simp
  · rfl

private theorem a179_geoWeight_product (n : ℕ) (first last : ℝ)
    (hf : 0 < first) (hl : 0 < last) (i j : Fin n) :
    a179_geoWeight n first last i * a179_geoWeight n first last j =
      first * Real.rpow (last/first)
        ((i.val:ℝ)/(2*((n:ℝ)-1)) + (j.val:ℝ)/(2*((n:ℝ)-1))) := by
  unfold a179_geoWeight
  calc
    _ = (Real.sqrt first * Real.sqrt first) *
        (Real.rpow (last/first) ((i.val:ℝ)/(2*((n:ℝ)-1))) *
          Real.rpow (last/first) ((j.val:ℝ)/(2*((n:ℝ)-1)))) := by ring
    _ = _ := by
      simp only [Real.rpow_eq_pow]
      rw [Real.mul_self_sqrt hf.le, Real.rpow_add (div_pos hl hf)]

private theorem a179_geoWeight_diag (n : ℕ) (hn : 2 ≤ n) (first last : ℝ)
    (hf : 0 < first) (hl : 0 < last) (i : Fin n) :
    a179_geoWeight n first last i * a179_geoWeight n first last i =
      geometricEntries n first last i := by
  rw [a179_geometric_entry n hn first last hf i, a179_geoWeight_product n first last hf hl]
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n:ℝ)-1 ≠ 0 := by linarith
  have he : (i.val:ℝ)/(2*((n:ℝ)-1)) + (i.val:ℝ)/(2*((n:ℝ)-1)) =
      (i.val:ℝ)/((n:ℝ)-1) := by field_simp; ring
  rw [he]

private theorem a179_geoWeight_adj (n : ℕ) (hn : 2 ≤ n) (first last : ℝ)
    (hf : 0 < first) (hl : 0 < last) (i j : Fin n) (hij : i.val+2=j.val) :
    a179_geoWeight n first last i * a179_geoWeight n first last j =
      first * Real.rpow (last/first) (((i.val:ℝ)+1)/((n:ℝ)-1)) := by
  rw [a179_geoWeight_product n first last hf hl]
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n:ℝ)-1 ≠ 0 := by linarith
  have hj : (j.val:ℝ) = (i.val:ℝ)+2 := by exact_mod_cast hij.symm
  have he : (i.val:ℝ)/(2*((n:ℝ)-1)) + (j.val:ℝ)/(2*((n:ℝ)-1)) =
      ((i.val:ℝ)+1)/((n:ℝ)-1) := by rw [hj]; field_simp; ring
  rw [he]

theorem solution (n : ℕ) (hn : 0 < n) (first last : ℝ)
    (hfirst : last < first) (hlast : 0 < last)
    (hendpoint : n = 1 → first = last) :
    (geometricMatrix n first last).PosSemidef := by
  classical
  have hn2 : 2 ≤ n := by
    by_contra h
    have hn1 : n = 1 := by omega
    have heq := hendpoint hn1
    linarith
  have hf : 0 < first := hlast.trans hfirst
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if i=j then (if i.val < 2 ∨ n ≤ i.val+2 then 1 else 2)
    else if i.val+2=j.val ∨ j.val+2=i.val then -1 else 0
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (a179_geoWeight n first last)
  have hB : B.PosSemidef := a179_step_matrix_psd n
  have hC : ((1/2:ℝ) • (D.conjTranspose * B * D)).PosSemidef :=
    (hB.conjTranspose_mul_mul_same D).smul (by norm_num : (0:ℝ) ≤ 1/2)
  have hentry (i j : Fin n) :
      (D.conjTranspose * B * D) i j =
        a179_geoWeight n first last i * B i j * a179_geoWeight n first last j := by
    simp only [D, Matrix.diagonal_conjTranspose, star_trivial,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  have heq : (1/2:ℝ) • (D.conjTranspose * B * D) = geometricMatrix n first last := by
    ext i j
    change (1/2:ℝ) * (D.conjTranspose * B * D) i j = geometricMatrix n first last i j
    rw [hentry]
    by_cases hij : i=j
    · subst j
      simp only [B, geometricMatrix, ↓reduceIte]
      have hdiag := a179_geoWeight_diag n hn2 first last hf hlast i
      by_cases hb : i.val < 2 ∨ n ≤ i.val+2
      · simp only [if_pos hb]
        rw [← hdiag]
        ring
      · simp only [if_neg hb]
        rw [← hdiag]
        ring
    · simp only [B, geometricMatrix, if_neg hij]
      by_cases hij2 : i.val+2=j.val
      · simp only [hij2, true_or, if_true]
        rw [← a179_geoWeight_adj n hn2 first last hf hlast i j hij2]
        ring
      · by_cases hji2 : j.val+2=i.val
        · simp only [hij2, hji2, false_or, if_false, if_true]
          rw [← a179_geoWeight_adj n hn2 first last hf hlast j i hji2]
          ring
        · simp [hij2, hji2]
  rw [heq] at hC
  exact hC

