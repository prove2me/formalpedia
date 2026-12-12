-- Prove2me | solution 1 for StabExtentRank.corollary_4_9
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T04:43:51.297093+00:00
-- url     : https://prove2.me/submissions/3d9e4a24-e2a9-408b-b605-5638be0a315e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_24.hex_f7.Thm_StabExtentRank_theorem_4_7

open Matrix StabilizerRank StabExtentRank

private theorem lamC_eq_zero_of_cliffRank_eq_zero {n : ℕ} (A : Op n) (hA : cliffRank A = 0) :
    lamC A = 0 := by
  let ranks : Set ℕ := {m | ∃ (c : Fin m → ℂ) (C : Fin m → Op n),
    (∀ j, IsCliffordUnitary (C j)) ∧ A = ∑ j, c j • C j}
  let costs : Set ℝ := {s | ∃ (m : ℕ) (c : Fin m → ℂ) (C : Fin m → Op n),
    (∀ j, IsCliffordUnitary (C j)) ∧ A = ∑ j, c j • C j ∧ s = ∑ j, ‖c j‖}
  change sInf ranks = 0 at hA
  change sInf costs = 0
  by_cases hex : ranks.Nonempty
  · have hzero : (0 : ℕ) ∈ ranks := hA ▸ Nat.sInf_mem hex
    obtain ⟨c, C, hC, hsum⟩ := hzero
    have hmem : (0 : ℝ) ∈ costs := ⟨0, c, C, hC, hsum, by simp⟩
    have hcost : ∀ s ∈ costs, 0 ≤ s := by
      rintro s ⟨m, c', C', hC', hsum', rfl⟩
      positivity
    exact le_antisymm (csInf_le ⟨0, hcost⟩ hmem) (Real.sInf_nonneg hcost)
  · have hempty : costs = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro s ⟨m, c, C, hC, hsum, hcost⟩
      exact hex ⟨m, c, C, hC, hsum⟩
    rw [hempty, Real.sInf_empty]

private theorem four_pow_eq_two_rpow (m : ℕ) : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * (m : ℝ)) := by
  rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
  norm_num

private theorem finite_factors (k : ℕ) (hk : 0 < k) :
    ((4 : ℝ) ^ k - 1) / 3 ≤ boundB k ∨
      ∃ r : ℕ, 2 ≤ r ∧ r ≤ k ∧
        (2 * (k : ℝ)) ^ (4 * r) * (((4 : ℝ) ^ (k / r + 1) - 1) / 3) ≤ boundB k := by
  let L : ℝ := Real.logb 2 (2 * (k : ℝ))
  let S : ℝ := Real.sqrt ((k : ℝ) * L)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 1 ≤ L := by
    change 1 ≤ Real.logb 2 (2 * (k : ℝ))
    rw [← Real.logb_self_eq_one (by norm_num : 1 < (2 : ℝ))]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hLpos : 0 < L := by linarith
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSsq : S ^ 2 = (k : ℝ) * L := Real.sq_sqrt (by positivity)
  have hB : boundB k = (2 : ℝ) ^ (12 * S) := by simp [boundB, hk.ne', L, S]
  by_cases hsmall : (k : ℝ) ≤ 8 * L
  · left
    have hsq : (k : ℝ) ^ 2 ≤ (3 * S) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (k : ℝ))]
    have hle : (k : ℝ) ≤ 3 * S := (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
    calc
      ((4 : ℝ) ^ k - 1) / 3 ≤ (4 : ℝ) ^ k := by linarith [pow_nonneg (by norm_num : 0 ≤ (4 : ℝ)) k]
      _ = (2 : ℝ) ^ (2 * (k : ℝ)) := four_pow_eq_two_rpow k
      _ ≤ boundB k := by
        rw [hB]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · right
    have hlarge : 8 * L < (k : ℝ) := lt_of_not_ge hsmall
    let x : ℝ := Real.sqrt ((k : ℝ) / L)
    let r : ℕ := ⌈x⌉₊
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hxsq : x ^ 2 = (k : ℝ) / L := Real.sq_sqrt (by positivity)
    have hxx : x * x * L = (k : ℝ) := by
      rw [← pow_two, hxsq, div_mul_cancel₀ _ hLpos.ne']
    have hxL : x * L = S := by
      apply (sq_eq_sq₀ (by positivity) hS).mp
      rw [hSsq]
      calc
        (x * L) ^ 2 = (x * x * L) * L := by ring
        _ = (k : ℝ) * L := by rw [hxx]
    have hx2 : 1 < x := by
      by_contra! hx1
      have hsquare : x ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ hx zero_le_one).mpr hx1
      nlinarith [mul_le_mul_of_nonneg_right hsquare hLpos.le]
    have hr2 : 2 ≤ r := by
      apply Nat.add_one_le_iff.mpr
      exact Nat.lt_ceil.mpr (by simpa using hx2)
    have hxk : x ≤ (k : ℝ) := by
      apply (sq_le_sq₀ hx (by positivity)).mp
      rw [hxsq]
      apply (div_le_iff₀ hLpos).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (by positivity : 0 ≤ (k : ℝ)),
        mul_nonneg (sub_nonneg.mpr hL) (by positivity : 0 ≤ (k : ℝ) ^ 2)]
    have hrk : r ≤ k := Nat.ceil_le.mpr hxk
    have hrx : x ≤ (r : ℝ) := Nat.le_ceil x
    have hrx' : (r : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
    have hSL : L ≤ S := hxL ▸ (by nlinarith [mul_nonneg (sub_nonneg.mpr hx2.le) hLpos.le])
    have hdiv : ((k / r : ℕ) : ℝ) ≤ S := by
      have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hmul : ((k / r : ℕ) : ℝ) * r ≤ (k : ℝ) := by exact_mod_cast k.div_mul_le_self r
      apply le_of_mul_le_mul_right (hmul.trans ?_) hrpos
      calc
        (k : ℝ) = x * S := by rw [← hxL, ← hxx]; ring
        _ ≤ S * r := by rw [mul_comm S]; gcongr
    have hexponent : 4 * (r : ℝ) * L + 2 * (((k / r : ℕ) : ℝ) + 1) ≤ 12 * S := by
      have hrL := mul_le_mul_of_nonneg_right hrx' hLpos.le
      linarith only [hrL, hdiv, hSL, hL, hxL]
    refine ⟨r, hr2, hrk, ?_⟩
    have hbase : (2 : ℝ) ^ L = 2 * (k : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have hleft : (2 * (k : ℝ)) ^ (4 * r) = (2 : ℝ) ^ (4 * (r : ℝ) * L) := by
      rw [← hbase, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
      push_cast
      ring_nf
    calc
      (2 * (k : ℝ)) ^ (4 * r) * (((4 : ℝ) ^ (k / r + 1) - 1) / 3) ≤
          (2 * (k : ℝ)) ^ (4 * r) * (4 : ℝ) ^ (k / r + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [pow_nonneg (by norm_num : 0 ≤ (4 : ℝ)) (k / r + 1)]
      _ = (2 : ℝ) ^ (4 * (r : ℝ) * L + 2 * (((k / r : ℕ) : ℝ) + 1)) := by
        rw [hleft, four_pow_eq_two_rpow, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        push_cast
        ring_nf
      _ ≤ boundB k := by
        rw [hB]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexponent

theorem solution (n k : ℕ) (A : Op n) (hA : cliffRank A ≤ k) :
    lamC A ^ 2 ≤ boundB k * ((2 : ℝ) ^ n)⁻¹ * frobSq A := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [lamC_eq_zero_of_cliffRank_eq_zero A (Nat.le_zero.mp hA)]
    simp [boundB]
  have hfrob : 0 ≤ frobSq A := by unfold frobSq; positivity
  obtain ⟨hblock, hsingle⟩ := theorem_4_7 n k A hA
  rcases finite_factors k hk with hsmall | ⟨r, hr, hrk, hlarge⟩
  · exact (hsingle hk).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall (by positivity)) hfrob)
  · exact (hblock (hr.trans hrk) r hr hrk).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlarge (by positivity)) hfrob)
