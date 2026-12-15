-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P99.loss_amplifies_coin_disturbance
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:37:15.549806+00:00
-- url     : https://prove2.me/submissions/88df496a-1e97-4837-a10e-c4dec857efd4

import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99
open scoped Matrix ComplexConjugate ComplexOrder BigOperators

noncomputable section

set_option maxHeartbeats 800000

private lemma kron_diag_entry {n : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (rho : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ)
    (x m : Qubits n) :
    (Matrix.kronecker H (1 : Matrix (Qubits n) (Qubits n) ℂ) * rho *
      (Matrix.kronecker H (1 : Matrix (Qubits n) (Qubits n) ℂ)).conjTranspose)
      (x, m) (x, m)
      = ∑ a : Qubits n, ∑ b : Qubits n,
          H x a * rho (a, m) (b, m) * star (H x b) := by
  simp only [Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, mul_one, ite_mul, mul_ite,
    mul_zero, zero_mul, Fintype.sum_prod_type]
  have hstar : ∀ (P : Prop) [Decidable P] (z : ℂ),
      star (if P then z else 0) = if P then star z else 0 := by
    intro P _ z; split_ifs <;> simp
  simp_rw [hstar]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

private lemma sum_mask_diag {n : ℕ} (H : Matrix (Qubits n) (Qubits n) ℂ)
    (rho : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ)
    (x : Qubits n) :
    (∑ m : Qubits n, (Matrix.kronecker H (1 : Matrix (Qubits n) (Qubits n) ℂ) * rho *
      (Matrix.kronecker H (1 : Matrix (Qubits n) (Qubits n) ℂ)).conjTranspose) (x, m) (x, m))
      = (H * traceRight rho * H.conjTranspose) x x := by
  simp only [Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, mul_one, ite_mul, mul_ite,
    mul_zero, zero_mul, Fintype.sum_prod_type]
  have hstar : ∀ (P : Prop) [Decidable P] (z : ℂ),
      star (if P then z else 0) = if P then star z else 0 := by
    intro P _ z; split_ifs <;> simp
  simp_rw [hstar]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [traceRight, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ a : Qubits n, ∑ b : Qubits n, ∑ c : Qubits n,
        H x c * rho (c, a) (b, a) * star (H x b)
      = ∑ b : Qubits n, ∑ a : Qubits n, ∑ c : Qubits n,
          H x c * rho (c, a) (b, a) * star (H x b) := Finset.sum_comm
    _ = ∑ b : Qubits n, ∑ c : Qubits n, ∑ a : Qubits n,
          H x c * rho (c, a) (b, a) * star (H x b) := by
        apply Finset.sum_congr rfl
        intro b _
        exact Finset.sum_comm

private lemma densityProb_nonneg_psd {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (z : ι) :
    0 ≤ densityProb ρ z := by
  have h := Matrix.PosSemidef.diag_nonneg hρ (i := z)
  rw [Complex.nonneg_iff] at h
  exact h.1

private lemma densityProb_traceLeft {n : ℕ}
    (rho : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ)
    (mask : Qubits n) :
    densityProb (traceLeft rho) mask = ∑ x, densityProb rho (x, mask) := by
  simp [densityProb, traceLeft]

private lemma bad_mask_block_zero {n : ℕ}
    (rho : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ)
    (hρ : IsDensityMatrix rho) (mask : Qubits n)
    (hzero : densityProb (traceLeft rho) mask = 0) :
    ∀ a b : Qubits n, rho (a, mask) (b, mask) = 0 := by
  have hsum : ∑ x : Qubits n, densityProb rho (x, mask) = 0 := by
    rw [← densityProb_traceLeft]; exact hzero
  have hdiagprob : ∀ x : Qubits n, densityProb rho (x, mask) = 0 := by
    intro x
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => densityProb_nonneg_psd hρ.1 (z, mask))).mp hsum x (Finset.mem_univ x)
  let e : Qubits n → Qubits n × Qubits n := fun x => (x, mask)
  have hsub : (rho.submatrix e e).PosSemidef := hρ.1.submatrix e
  have htr : (rho.submatrix e e).trace = 0 := by
    rw [Matrix.trace]
    have hterm : ∀ x : Qubits n, (rho.submatrix e e) x x = 0 := by
      intro x
      have hr : (rho (x, mask) (x, mask)).re = 0 := hdiagprob x
      have hherm : star (rho (x, mask) (x, mask)) = rho (x, mask) (x, mask) :=
        hρ.1.1.apply (x, mask) (x, mask)
      have him : (rho (x, mask) (x, mask)).im = 0 := by
        have h1 : -(rho (x, mask) (x, mask)).im = (rho (x, mask) (x, mask)).im := by
          simpa [Complex.star_def] using congrArg Complex.im hherm
        linarith
      apply Complex.ext
      · simpa using hr
      · simpa using him
    simpa using Finset.sum_eq_zero (fun x _ => hterm x)
  have hzeroSub : rho.submatrix e e = 0 := (hsub.trace_eq_zero_iff).mp htr
  intro a b
  have := congrFun (congrFun hzeroSub a) b
  simpa [Matrix.submatrix, e] using this

private lemma retained_event_imp {n : ℕ} {delta loss : ℝ}
    (hdelta : 0 ≤ delta ∧ delta ≤ 1)
    (hloss : 0 ≤ loss ∧ loss < 1)
    (x m : Qubits n)
    (hgood : ¬ loss * (n : ℝ) < (hammingWeight m : ℝ))
    (hP : delta / (1 - loss) ≤ retainedMinusFraction m x) :
    (n : ℝ) * delta ≤ (hammingWeight x : ℝ) := by
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hLle : (hammingWeight m : ℝ) ≤ loss * (n : ℝ) := le_of_not_gt hgood
    have hloss1 : 0 < 1 - loss := by linarith [hloss.2]
    have hdenpos : 0 < (n : ℝ) - (hammingWeight m : ℝ) := by
      have : loss * (n : ℝ) < (n : ℝ) := by nlinarith
      linarith
    have hK : (retainedMinusCount m x : ℝ) ≤ (hammingWeight x : ℝ) := by
      have hcard : retainedMinusCount m x ≤ hammingWeight x := by
        unfold retainedMinusCount hammingWeight
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.2
      exact_mod_cast hcard
    have hP' : delta / (1 - loss) * ((n : ℝ) - (hammingWeight m : ℝ)) ≤
        (retainedMinusCount m x : ℝ) := by
      unfold retainedMinusFraction at hP
      exact (le_div_iff₀ hdenpos).mp hP
    have hNle : (1 - loss) * (n : ℝ) ≤ (n : ℝ) - (hammingWeight m : ℝ) := by
      nlinarith
    have hcoef0 : 0 ≤ delta / (1 - loss) := div_nonneg hdelta.1 (le_of_lt hloss1)
    have hmul := mul_le_mul_of_nonneg_left hNle hcoef0
    have heq : delta / (1 - loss) * ((1 - loss) * (n : ℝ)) = delta * (n : ℝ) := by
      field_simp [hloss1.ne']
    rw [heq] at hmul
    nlinarith

private lemma loss_pointwise {n : ℕ} {delta loss : ℝ}
    (hdelta : 0 ≤ delta ∧ delta ≤ 1)
    (hloss : 0 ≤ loss ∧ loss < 1)
    (rho : Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ)
    (hρ : IsDensityMatrix rho) (hmask : LossBudget rho loss) :
    retainedLossFailure rho delta loss ≤ coinXFailure (traceRight rho) delta := by
  classical
  let H := hadamardN n
  let B := Matrix.kronecker H (1 : Matrix (Qubits n) (Qubits n) ℂ)
  have hPsi_psd : (B * rho * B.conjTranspose).PosSemidef :=
    hρ.1.mul_mul_conjTranspose_same B
  have hD_nonneg : ∀ x m, 0 ≤ densityProb (B * rho * B.conjTranspose) (x, m) :=
    fun x m => densityProb_nonneg_psd hPsi_psd (x, m)
  have hsum_mask : ∀ x : Qubits n,
      (∑ m : Qubits n, densityProb (B * rho * B.conjTranspose) (x, m)) =
        densityProb (H * traceRight rho * H.conjTranspose) x := by
    intro x
    have hc := sum_mask_diag H rho x
    calc
      (∑ m : Qubits n, densityProb (B * rho * B.conjTranspose) (x, m))
          = (∑ m : Qubits n, (B * rho * B.conjTranspose) (x, m) (x, m)).re := by
              simp [densityProb]
        _ = ((H * traceRight rho * H.conjTranspose) x x).re := by rw [hc]
        _ = densityProb (H * traceRight rho * H.conjTranspose) x := rfl
  have hxle : ∀ x : Qubits n,
      (∑ m : Qubits n, if delta / (1 - loss) ≤ retainedMinusFraction m x then
          densityProb (B * rho * B.conjTranspose) (x, m) else 0)
        ≤ if (n : ℝ) * delta ≤ (hammingWeight x : ℝ) then
            densityProb (H * traceRight rho * H.conjTranspose) x else 0 := by
    intro x
    by_cases hQ : (n : ℝ) * delta ≤ (hammingWeight x : ℝ)
    · rw [if_pos hQ, ← hsum_mask x]
      apply Finset.sum_le_sum
      intro m _
      by_cases hP : delta / (1 - loss) ≤ retainedMinusFraction m x
      · rw [if_pos hP]
      · rw [if_neg hP]; exact hD_nonneg x m
    · rw [if_neg hQ]
      have hsumzero : (∑ m : Qubits n,
          if delta / (1 - loss) ≤ retainedMinusFraction m x then
            densityProb (B * rho * B.conjTranspose) (x, m) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        by_cases hbad : loss * (n : ℝ) < (hammingWeight m : ℝ)
        · have hz : densityProb (traceLeft rho) m = 0 := hmask m hbad
          have hblock : ∀ a b : Qubits n, rho (a, m) (b, m) = 0 :=
            bad_mask_block_zero rho hρ m hz
          have hD0c : (B * rho * B.conjTranspose) (x, m) (x, m) = 0 := by
            rw [kron_diag_entry H rho x m]
            simp [hblock]
          have hD0 : densityProb (B * rho * B.conjTranspose) (x, m) = 0 := by
            simp [densityProb, hD0c]
          by_cases hP : delta / (1 - loss) ≤ retainedMinusFraction m x
          · rw [if_pos hP, hD0]
          · rw [if_neg hP]
        · have hPfalse : ¬ delta / (1 - loss) ≤ retainedMinusFraction m x := by
            intro hP
            exact hQ (retained_event_imp hdelta hloss x m hbad hP)
          rw [if_neg hPfalse]
      rw [hsumzero]
  rw [show retainedLossFailure rho delta loss =
      ∑ x : Qubits n, ∑ m : Qubits n,
        if delta / (1 - loss) ≤ retainedMinusFraction m x then
          densityProb (B * rho * B.conjTranspose) (x, m) else 0 by
      dsimp [retainedLossFailure, densityEvent]
      rw [Fintype.sum_prod_type]
      rfl]
  rw [show coinXFailure (traceRight rho) delta =
      ∑ x : Qubits n, if (n : ℝ) * delta ≤ (hammingWeight x : ℝ) then
        densityProb (H * traceRight rho * H.conjTranspose) x else 0 by
      dsimp [coinXFailure, densityEvent]]
  exact Finset.sum_le_sum (fun x _ => hxle x)

theorem solution (delta loss : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1)
    (hloss : 0 ≤ loss ∧ loss < 1)
    (rho : (n : ℕ) → Matrix (Qubits n × Qubits n) (Qubits n × Qubits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hmask : ∀ n, LossBudget (rho n) loss)
    (hbalanced : ExponentiallySmall
      (fun n => coinXFailure (traceRight (rho n)) delta)) :
    ExponentiallySmall (fun n => retainedLossFailure (rho n) delta loss) := by
  obtain ⟨C, hC, n0, hbound⟩ := hbalanced
  refine ⟨C, hC, n0, ?_⟩
  intro n hn
  exact le_trans (loss_pointwise hdelta hloss (rho n) (hstate n) (hmask n)) (hbound n hn)

end
