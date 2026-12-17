-- Prove2me | solution 1 for EPRPhase.claim_9_lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:20:00.58845+00:00
-- url     : https://prove2.me/submissions/0fb19b2e-b8da-40c6-a32a-840822c461e0

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

open EPRPhase

/-- AM–GM in the form `√(xy) ≤ (x + y)/2` for `x, y ≥ 0`. -/
private lemma sqrt_mul_le_half_add (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (x - y)]⟩

/-- The Gershgorin row bound `g(j) = d_j + B_j + B_{j-1}` with the AM–GM bounds
`B_j = ((j+1)(k-j) + (L-j)(L-k+j))/2`, `B_{j-1} = (j(k-j+1) + (L-j+1)(L-k+j-1))/2`. -/
private noncomputable def gRow (a K Lr x : ℝ) : ℝ :=
  a * ((K - x) * (Lr - x) + x * (Lr - 1 - (K - x))) +
    ((x + 1) * (K - x) + (Lr - x) * (Lr - K + x)) / 2 +
    (x * (K - x + 1) + (Lr - x + 1) * (Lr - K + x - 1)) / 2

/-- The row bound is at most the claimed bound on the whole range `0 ≤ x ≤ k`. -/
private lemma gRow_le (a K Lr x : ℝ) (ha : 4 ≤ a) (hK : 1 ≤ K) (hKL : K + 2 ≤ Lr)
    (hx0 : 0 ≤ x) (hxK : x ≤ K) :
    gRow a K Lr x ≤ a * Lr * (Lr - 1) - min ((a - 2) * Lr + 1 / 2) ((2 * a - 3) * Lr + (5 / 2 - 2 * a)) := by
  set R := a * Lr * (Lr - 1) - min ((a - 2) * Lr + 1 / 2) ((2 * a - 3) * Lr + (5 / 2 - 2 * a)) with hR
  have hR1 : a * Lr * (Lr - 1) - ((a - 2) * Lr + 1 / 2) ≤ R := by
    have := min_le_left ((a - 2) * Lr + 1 / 2) ((2 * a - 3) * Lr + (5 / 2 - 2 * a)); linarith
  have hR2 : a * Lr * (Lr - 1) - ((2 * a - 3) * Lr + (5 / 2 - 2 * a)) ≤ R := by
    have := min_le_right ((a - 2) * Lr + 1 / 2) ((2 * a - 3) * Lr + (5 / 2 - 2 * a)); linarith
  -- endpoint values
  have hg0 : gRow a K Lr 0 = (a - 1) * K * Lr + Lr ^ 2 - 1 / 2 := by unfold gRow; ring
  have hgK : gRow a K Lr K = (a - 1) * K * (Lr - 1) + Lr ^ 2 - 1 / 2 := by unfold gRow; ring
  have hL0 : 0 ≤ Lr := by linarith
  have hE0 : gRow a K Lr 0 ≤ R := by
    rw [hg0]
    have h1 : 0 ≤ (a - 1) * Lr * (Lr - 2 - K) := by
      apply mul_nonneg (mul_nonneg (by linarith) hL0); linarith
    nlinarith
  have hEK : gRow a K Lr K ≤ R := by
    rw [hgK]
    have h1 : 0 ≤ (a - 1) * (Lr - 1) * (Lr - 2 - K) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)); linarith
    nlinarith
  -- convexity: (K - x) g(0) + x g(K) - K g(x) = 2(a-1) K x (K - x) ≥ 0
  have hconv : (K - x) * gRow a K Lr 0 + x * gRow a K Lr K - K * gRow a K Lr x
      = 2 * (a - 1) * K * x * (K - x) := by unfold gRow; ring
  have hnn : 0 ≤ 2 * (a - 1) * K * x * (K - x) := by
    apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hx0); linarith
  have hKpos : 0 < K := by linarith
  have h1 : K * gRow a K Lr x ≤ (K - x) * gRow a K Lr 0 + x * gRow a K Lr K := by linarith
  have h2 : (K - x) * gRow a K Lr 0 + x * gRow a K Lr K ≤ (K - x) * R + x * R := by
    have := mul_le_mul_of_nonneg_left hE0 (by linarith : (0 : ℝ) ≤ K - x)
    have := mul_le_mul_of_nonneg_left hEK hx0
    linarith
  have h3 : K * gRow a K Lr x ≤ K * R := by nlinarith
  exact le_of_mul_le_mul_left h3 hKpos

theorem solution (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (hk1 : 1 ≤ k)
    (hk2 : k ≤ L - 2) :
    eigDesc (Nmat a L k) 0 ≤
      a * L * ((L : ℝ) - 1) - min ((a - 2) * L + 1 / 2) ((2 * a - 3) * L + (5 / 2 - 2 * a)) := by
  have hkL : (k : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ L)
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  set R := a * L * ((L : ℝ) - 1) - min ((a - 2) * L + 1 / 2) ((2 * a - 3) * L + (5 / 2 - 2 * a))
    with hR
  -- every eigenvalue is at most `R`
  have key : ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (Nmat a L k)) μ → μ ≤ R := by
    intro μ hμ
    obtain ⟨j, hj⟩ := eigenvalue_mem_ball hμ
    rw [Metric.mem_closedBall, Real.dist_eq] at hj
    have hμle : μ ≤ Nmat a L k j j + ∑ i ∈ Finset.univ.erase j, ‖Nmat a L k j i‖ := by
      have := le_abs_self (μ - Nmat a L k j j); linarith
    have hjk : j.val ≤ k := Nat.lt_succ_iff.mp j.isLt
    -- termwise bound of the off-diagonal row
    have hterm : ∀ i ∈ Finset.univ.erase j, ‖Nmat a L k j i‖ ≤
        (if i.val = j.val + 1 then Noff L k j.val else 0) +
          (if i.val + 1 = j.val then Noff L k i.val else 0) := by
      intro i hi
      have hji : j ≠ i := fun h => (Finset.ne_of_mem_erase hi) h.symm
      have hn1 : 0 ≤ Noff L k j.val := Real.sqrt_nonneg _
      have hn2 : 0 ≤ Noff L k i.val := Real.sqrt_nonneg _
      have hN : Nmat a L k j i = if i.val = j.val + 1 then Noff L k j.val
          else if j.val = i.val + 1 then Noff L k i.val else 0 := by
        simp only [Nmat]
        rw [if_neg hji]
      rw [hN]
      by_cases h1 : i.val = j.val + 1
      · have h2 : ¬ (i.val + 1 = j.val) := by omega
        rw [if_pos h1, if_pos h1, if_neg h2, add_zero, Real.norm_eq_abs, abs_of_nonneg hn1]
      · by_cases h3 : j.val = i.val + 1
        · have h4 : i.val + 1 = j.val := by omega
          rw [if_neg h1, if_pos h3, if_neg h1, if_pos h4, zero_add, Real.norm_eq_abs,
            abs_of_nonneg hn2]
        · have h4 : ¬ (i.val + 1 = j.val) := by omega
          rw [if_neg h1, if_neg h3, if_neg h1, if_neg h4, norm_zero, add_zero]
    have hsum1 : ∑ i : Fin (k + 1), (if i.val = j.val + 1 then Noff L k j.val else 0) =
        if j.val + 1 < k + 1 then Noff L k j.val else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun m => if m = j.val + 1 then Noff L k j.val else 0) (k + 1)]
      simp only [Finset.sum_ite_eq', Finset.mem_range]
    have hsum2 : ∑ i : Fin (k + 1), (if i.val + 1 = j.val then Noff L k i.val else 0) =
        if 1 ≤ j.val then Noff L k (j.val - 1) else 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun m => if m + 1 = j.val then Noff L k m else 0) (k + 1)]
      have hcongr : ∀ m ∈ Finset.range (k + 1),
          (if m + 1 = j.val then Noff L k m else 0) =
            (if m = j.val - 1 then (if 1 ≤ j.val then Noff L k m else 0) else 0) := by
        intro m _
        by_cases h1 : m + 1 = j.val
        · have h2 : m = j.val - 1 := by omega
          have h3 : 1 ≤ j.val := by omega
          rw [if_pos h1, if_pos h2, if_pos h3]
        · by_cases h2 : m = j.val - 1
          · have h3 : ¬ (1 ≤ j.val) := by omega
            rw [if_neg h1, if_pos h2, if_neg h3]
          · rw [if_neg h1, if_neg h2]
      rw [Finset.sum_congr rfl hcongr]
      have hmem : j.val - 1 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      simp only [Finset.sum_ite_eq', hmem, if_true]
    have hrow : ∑ i ∈ Finset.univ.erase j, ‖Nmat a L k j i‖ ≤
        (if j.val + 1 < k + 1 then Noff L k j.val else 0) +
          (if 1 ≤ j.val then Noff L k (j.val - 1) else 0) := by
      calc ∑ i ∈ Finset.univ.erase j, ‖Nmat a L k j i‖
          ≤ ∑ i ∈ Finset.univ.erase j, ((if i.val = j.val + 1 then Noff L k j.val else 0) +
              (if i.val + 1 = j.val then Noff L k i.val else 0)) := Finset.sum_le_sum hterm
        _ ≤ ∑ i : Fin (k + 1), ((if i.val = j.val + 1 then Noff L k j.val else 0) +
              (if i.val + 1 = j.val then Noff L k i.val else 0)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            intro i _ _
            have hn1 : 0 ≤ Noff L k j.val := Real.sqrt_nonneg _
            have hn2 : 0 ≤ Noff L k i.val := Real.sqrt_nonneg _
            apply add_nonneg <;> split_ifs <;> linarith
        _ = _ := by rw [Finset.sum_add_distrib, hsum1, hsum2]
    -- AM–GM bounds on the two off-diagonal entries
    set x : ℝ := (j.val : ℝ) with hx
    have hx0 : 0 ≤ x := Nat.cast_nonneg _
    have hxk : x ≤ (k : ℝ) := by rw [hx]; exact_mod_cast hjk
    have hB1 : (if j.val + 1 < k + 1 then Noff L k j.val else 0) ≤
        ((x + 1) * (k - x) + (L - x) * (L - k + x)) / 2 := by
      split_ifs with h
      · have hlt : x + 1 ≤ (k : ℝ) := by rw [hx]; exact_mod_cast (by omega : j.val + 1 ≤ k)
        unfold Noff
        rw [show ((j.val : ℝ) + 1) * ((j.val : ℝ) - k + L) * ((k : ℝ) - j.val) * ((L : ℝ) - j.val)
            = ((x + 1) * (k - x)) * ((L - x) * (L - k + x)) by rw [hx]; ring]
        apply sqrt_mul_le_half_add
        · apply mul_nonneg <;> linarith
        · apply mul_nonneg <;> linarith
      · have : 0 ≤ (x + 1) * (k - x) := by apply mul_nonneg <;> linarith
        have : 0 ≤ (L - x) * (L - k + x) := by apply mul_nonneg <;> linarith
        linarith
    have hB2 : (if 1 ≤ j.val then Noff L k (j.val - 1) else 0) ≤
        (x * (k - x + 1) + (L - x + 1) * (L - k + x - 1)) / 2 := by
      split_ifs with h
      · have hcast : ((j.val - 1 : ℕ) : ℝ) = x - 1 := by
          rw [Nat.cast_sub h, Nat.cast_one]
        have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast h
        unfold Noff
        rw [hcast]
        rw [show (x - 1 + 1) * (x - 1 - k + L) * ((k : ℝ) - (x - 1)) * ((L : ℝ) - (x - 1))
            = (x * (k - x + 1)) * ((L - x + 1) * (L - k + x - 1)) by ring]
        apply sqrt_mul_le_half_add
        · apply mul_nonneg <;> linarith
        · apply mul_nonneg <;> linarith
      · have : 0 ≤ x * (k - x + 1) := by apply mul_nonneg <;> linarith
        have : 0 ≤ (L - x + 1) * (L - k + x - 1) := by apply mul_nonneg <;> linarith
        linarith
    have hdiag : Nmat a L k j j = a * (((k : ℝ) - x) * ((L : ℝ) - x) + x * ((L : ℝ) - 1 - ((k : ℝ) - x))) := by
      simp only [Nmat, if_true, Ndiag, hx]
    have hg := gRow_le a k L x ha hk1' hkL hx0 hxk
    unfold gRow at hg
    rw [hdiag] at hμle
    linarith
  -- conclude from the definition of `eigDesc`
  have hR0 : 0 ≤ R := by
    have hR1 : a * L * ((L : ℝ) - 1) - ((a - 2) * L + 1 / 2) ≤ R := by
      have := min_le_left ((a - 2) * (L : ℝ) + 1 / 2) ((2 * a - 3) * L + (5 / 2 - 2 * a)); linarith
    have hpos : 0 ≤ a * (L : ℝ) * ((L : ℝ) - 2) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    nlinarith
  unfold eigDesc
  rcases h : (Nmat a L k).charpoly.roots.sort (· ≥ ·) with _ | ⟨y, ys⟩
  · simpa using hR0
  · have hy : y ∈ (Nmat a L k).charpoly.roots := by
      have : y ∈ (Nmat a L k).charpoly.roots.sort (· ≥ ·) := by rw [h]; simp
      exact (Multiset.mem_sort _).1 this
    have hroot : (Nmat a L k).charpoly.IsRoot y :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).1 hy
    have hev : Module.End.HasEigenvalue (Matrix.toLin' (Nmat a L k)) y := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
      exact hroot
    simpa using key y hev
