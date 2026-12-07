-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P95.matrixUnitInversions
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:15:46.950936+00:00
-- url     : https://prove2.me/submissions/bf12d84b-7498-4765-96b1-51a2f78b1ec6

import Definitions.hex_ad.hex_c6.Def_QAlgorithms_Papers_Independent_Intake100_P95

open QAlgorithms.Papers.Independent.Intake100.P95

/-- Conjugating a matrix unit by a diagonal matrix scales it by `d i * conj (d j)`. -/
theorem localRev_adj_diagonal_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (i j : ι) :
    adjointConjugation (Matrix.diagonal d) (Matrix.single i j (1 : ℂ)) =
      (d i * star (d j)) • Matrix.single i j (1 : ℂ) := by
  unfold adjointConjugation
  ext a b
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · simp [h]

/-- The Kronecker product of diagonal one-qubit matrices is diagonal. -/
theorem localRev_kronAll_diagonal {n : ℕ} (f : Fin n → Bool → ℂ) :
    QAlgorithms.kronAll (fun q => Matrix.diagonal (f q)) =
      Matrix.diagonal (fun b : QAlgorithms.Qubits n => ∏ q, f q (b q)) := by
  ext y z
  simp only [QAlgorithms.kronAll, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, y q ≠ z q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

/-- `individualZRotation` as an explicit diagonal matrix. -/
theorem localRev_individualZRotation_eq {n : ℕ} (phi : Fin n → ℝ) :
    individualZRotation phi = Matrix.diagonal (fun b : QAlgorithms.Qubits n =>
      ∏ l, if b l then Complex.exp (Complex.I * (phi l : ℂ) / 2)
        else Complex.exp (-Complex.I * (phi l : ℂ) / 2)) := by
  unfold individualZRotation QAlgorithms.Papers.Independent.Next46.P21.zRotation
    QAlgorithms.Papers.Independent.Next46.P21.zPhase
  exact localRev_kronAll_diagonal _

theorem localRev_single_eq_neg_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (i j : ι) :
    c • Matrix.single i j (1 : ℂ) = -Matrix.single i j (1 : ℂ) ↔ c = -1 := by
  constructor
  · intro h
    have := congrFun (congrFun h i) j
    simpa using this
  · rintro rfl; simp

theorem solution {n : ℕ} (hn : 0 < n)
    (i j : QAlgorithms.Qubits n) (hij : i ≠ j) :
    (∃ theta : QAlgorithms.Qubits n → ℝ,
      (∑ k, theta k) = 0 ∧ OddPi (theta i - theta j) ∧
      adjointConjugation (torus theta) (Matrix.single i j (1 : ℂ)) = -Matrix.single i j (1 : ℂ)) ∧
    (∃ (l : Fin n) (phi : ℝ),
      adjointConjugation (individualZRotation (fun k => if k = l then phi else 0))
        (Matrix.single i j (1 : ℂ)) = -Matrix.single i j (1 : ℂ)) ∧
    (∀ phi : ℝ, adjointConjugation (jointZ n phi) (Matrix.single i j (1 : ℂ)) = -Matrix.single i j (1 : ℂ) →
      QAlgorithms.hammingWeight i ≠ QAlgorithms.hammingWeight j) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun k => if k = i then Real.pi / 2 else if k = j then -(Real.pi / 2) else 0,
      ?_, ?_, ?_⟩
    · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero]
      have h1 : (Finset.univ.filter fun k => k = i).card = 1 := by
        rw [Finset.filter_eq' Finset.univ i]; simp
      have h2 : ((Finset.univ.filter fun k => ¬ k = i).filter fun k => k = j).card = 1 := by
        rw [Finset.filter_eq']; simp [Ne.symm hij]
      rw [h1, h2]; simp
    · refine ⟨0, ?_⟩; simp [Ne.symm hij]
    · unfold torus
      rw [localRev_adj_diagonal_single, localRev_single_eq_neg_iff]
      simp only [if_true, if_neg (Ne.symm hij), if_neg hij]
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) +
          (starRingEnd ℂ) (-Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -(Real.pi * Complex.I) := by
        simp [Complex.conj_ofReal, map_ofNat]; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  · obtain ⟨l, hl⟩ : ∃ l, i l ≠ j l := by
      by_contra hc; push Not at hc; exact hij (funext hc)
    refine ⟨l, Real.pi, ?_⟩
    rw [localRev_individualZRotation_eq, localRev_adj_diagonal_single,
      localRev_single_eq_neg_iff]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase _ (fun k => if j k then _ else _) (Finset.mem_univ l)]
    have hrest : ∀ b : QAlgorithms.Qubits n, ∏ k ∈ Finset.univ.erase l,
        (if b k then Complex.exp (Complex.I * (((if k = l then Real.pi else 0 : ℝ)) : ℂ) / 2)
          else Complex.exp (-Complex.I * (((if k = l then Real.pi else 0 : ℝ)) : ℂ) / 2)) = 1 := by
      intro b
      refine Finset.prod_eq_one fun k hk => ?_
      rw [if_neg (Finset.ne_of_mem_erase hk)]; simp
    rw [hrest i, hrest j]
    simp only [mul_one]
    have hI : Complex.exp (Complex.I * (Real.pi : ℂ) / 2) = Complex.I := by
      rw [show Complex.I * (Real.pi : ℂ) / 2 = (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]; simp
    have hmI : Complex.exp (-Complex.I * (Real.pi : ℂ) / 2) = -Complex.I := by
      rw [show -Complex.I * (Real.pi : ℂ) / 2 = (-(Real.pi / 2) : ℝ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]; simp
    cases hi : i l <;> cases hj : j l <;> simp_all [Complex.conj_I]
  · intro phi h hw
    unfold jointZ at h
    rw [localRev_individualZRotation_eq, localRev_adj_diagonal_single,
      localRev_single_eq_neg_iff] at h
    have key : ∀ b : QAlgorithms.Qubits n, (∏ l, if b l then Complex.exp (Complex.I * (phi : ℂ) / 2)
        else Complex.exp (-Complex.I * (phi : ℂ) / 2)) =
        Complex.exp (Complex.I * (phi : ℂ) / 2) ^ QAlgorithms.hammingWeight b *
          Complex.exp (-Complex.I * (phi : ℂ) / 2) ^ (n - QAlgorithms.hammingWeight b) := by
      intro b
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun l => b l = true)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      unfold QAlgorithms.hammingWeight
      congr 2; omega
    rw [key i, key j, hw, Complex.star_def, Complex.mul_conj] at h
    have h' : Complex.normSq (Complex.exp (Complex.I * (phi : ℂ) / 2) ^ QAlgorithms.hammingWeight j *
          Complex.exp (-Complex.I * (phi : ℂ) / 2) ^ (n - QAlgorithms.hammingWeight j)) = -1 := by
      exact_mod_cast h
    linarith [Complex.normSq_nonneg (Complex.exp (Complex.I * (phi : ℂ) / 2) ^ QAlgorithms.hammingWeight j *
          Complex.exp (-Complex.I * (phi : ℂ) / 2) ^ (n - QAlgorithms.hammingWeight j))]
