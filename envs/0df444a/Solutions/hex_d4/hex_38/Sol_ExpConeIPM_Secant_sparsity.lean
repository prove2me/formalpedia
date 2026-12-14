-- Prove2me | solution 1 for ExpConeIPM.Secant.sparsity
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:14:09.789226+00:00
-- url     : https://prove2.me/submissions/8b79b513-49c7-40bf-b441-98158e36e904

import Mathlib
import Definitions.hex_b0.hex_22.Def_ExpConeIPM_Secant_Recursion

open Matrix ExpConeIPM.Secant

private lemma scaled_outer_apply {n : ℕ} {q : ℝ} (hq : 0 < q) (v w : Fin n → ℝ) :
    vecMulVec ((Real.sqrt q)⁻¹ • v) ((Real.sqrt q)⁻¹ • v) *ᵥ w =
      ((v ⬝ᵥ w) / q) • v := by
  rw [vecMulVec_mulVec, op_smul_eq_smul, smul_dotProduct, smul_eq_mul, smul_smul,
    mul_right_comm, ← sq, inv_pow, Real.sq_sqrt hq.le, div_eq_mul_inv, mul_comm]

-- Each column pair uses common coefficients in the original matrices. These
-- coefficients are unchanged on the trailing indices and vanish for past columns.
private lemma column_coefficients {n p : ℕ} (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ)
    (hPD : (Y₀ᵀ * S₀).PosDef) (j : ℕ) (hjp : j ≤ p) :
    ∀ k : Fin p, ∃ z : Fin p → ℝ,
      Ys Y₀ S₀ j *ᵥ unitVec k = Y₀ *ᵥ z ∧ Ss Y₀ S₀ j *ᵥ unitVec k = S₀ *ᵥ z ∧
      (∀ i : Fin p, j ≤ i.val → z i = unitVec k i) ∧ (k.val < j → z = 0) := by
  induction j with
  | zero =>
    intro k
    exact ⟨unitVec k, rfl, rfl, fun _ _ => rfl, fun hk => (Nat.not_lt_zero _ hk).elim⟩
  | succ j ih =>
    have hj : j < p := hjp
    let l : Fin p := ⟨j, hj⟩
    choose z hY hS htail hzero using ih hj.le
    have hn : z l ≠ 0 := by
      have h := htail l l (le_refl j)
      intro he
      simp [he, unitVec] at h
    let q := (Y₀ *ᵥ z l) ⬝ᵥ (S₀ *ᵥ z l)
    have hq : 0 < q := by
      unfold q
      rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec]
      simpa only [star_trivial] using hPD.dotProduct_mulVec_pos hn
    have hnext : pair Y₀ S₀ (j + 1) = step l (Ys Y₀ S₀ j) (Ss Y₀ S₀ j) := by
      rw [pair, dif_pos hj]
      rfl
    intro k
    have hsym : S₀ᵀ * Y₀ = Y₀ᵀ * S₀ := by
      simpa only [transpose_mul, transpose_transpose] using (isHermitian_iff_isSymm.mp hPD.1).eq
    have hcross : (S₀ *ᵥ z l) ⬝ᵥ (Y₀ *ᵥ z k) = (Y₀ *ᵥ z l) ⬝ᵥ (S₀ *ᵥ z k) := by
      rw [dotProduct_mulVec, vecMul_mulVec, dotProduct_mulVec, vecMul_mulVec, hsym]
    let c := ((Y₀ *ᵥ z l) ⬝ᵥ (S₀ *ᵥ z k)) / q
    refine ⟨z k - c • z l, ?_, ?_, ?_, ?_⟩
    · change (pair Y₀ S₀ (j + 1)).1 *ᵥ unitVec k = _
      rw [hnext]
      simp only [step, sub_mulVec, ← mulVec_mulVec, colInner, hY, hS, scaled_outer_apply hq,
        mulVec_sub, mulVec_smul, c, q]
    · change (pair Y₀ S₀ (j + 1)).2 *ᵥ unitVec k = _
      rw [hnext]
      simp only [step, sub_mulVec, ← mulVec_mulVec, colInner, hY, hS, scaled_outer_apply hq,
        hcross, mulVec_sub, mulVec_smul, c, q]
    · intro i hi
      have hil : i ≠ l := Fin.ne_of_val_ne (Nat.ne_of_gt hi)
      simp [Pi.sub_apply, htail k i (Nat.le_of_succ_le hi), htail l i (Nat.le_of_succ_le hi),
        unitVec, hil]
    · intro hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
      · simp [c, hzero k hlt]
      · have hkl : k = l := Fin.ext heq
        subst k
        have hc : ((Y₀ *ᵥ z l) ⬝ᵥ (S₀ *ᵥ z l)) / q = 1 := div_self hq.ne'
        simp [c, hc]

theorem solution {n p : ℕ} (Y₀ S₀ : Matrix (Fin n) (Fin p) ℝ) (hPD : (Y₀ᵀ * S₀).PosDef)
    (k : Fin p) (j : ℕ) (hkj : (k : ℕ) < j) (hjp : j ≤ p) :
    Ys Y₀ S₀ j *ᵥ unitVec k = 0 ∧ Ss Y₀ S₀ j *ᵥ unitVec k = 0 := by
  obtain ⟨z, hY, hS, _, hz⟩ := column_coefficients Y₀ S₀ hPD j hjp k
  simp [hY, hS, hz hkj]
