-- Prove2me | solution 1 for P06_CartesianIPSCertificateUpperBounds
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T10:00:37.312404+00:00
-- url     : https://prove2.me/submissions/aa7bd014-57f4-4222-b6a6-bc1524af022e

import Definitions.hex_74.hex_24.Def_P06_CartesianIPSModel

open MvPolynomial
noncomputable section
namespace CartesianSlots

private theorem tdAddLe {σ : Type} {R : Type} [CommSemiring R]
    (p q : MvPolynomial σ R) {n : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) :
    (p + q).totalDegree ≤ n :=
  (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)

private theorem tdXLeOne (i : Fin 13) :
    (X i : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 1 := by
  simp

private theorem tdProductXXLeTwo (i j : Fin 13) :
    ((X i : MvPolynomial (Fin 13) (ZMod 2)) * X j).totalDegree ≤ 2 := by
  calc
    _ ≤ (X i : MvPolynomial (Fin 13) (ZMod 2)).totalDegree +
      (X j : MvPolynomial (Fin 13) (ZMod 2)).totalDegree := totalDegree_mul _ _
    _ ≤ 2 := by simp

private theorem tdProductXXXLeThree (i j k : Fin 13) :
    (((X i : MvPolynomial (Fin 13) (ZMod 2)) * X j) * X k).totalDegree ≤ 3 := by
  calc
    _ ≤ ((X i : MvPolynomial (Fin 13) (ZMod 2)) * X j).totalDegree +
      (X k : MvPolynomial (Fin 13) (ZMod 2)).totalDegree := totalDegree_mul _ _
    _ ≤ 3 := by
      exact (Nat.add_le_add (tdProductXXLeTwo i j) (tdXLeOne k)).trans
        (by decide : 2 + 1 ≤ 3)

private theorem tdLinearTripleLeOne (i j k : Fin 13) :
    (X i + X j + X k : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 1 := by
  apply tdAddLe
  · apply tdAddLe <;> simp
  · simp

private theorem tdVariableTimesTripleLeTwo (i j k l : Fin 13) :
    ((X i : MvPolynomial (Fin 13) (ZMod 2)) * (X j + X k + X l)).totalDegree ≤ 2 := by
  calc
    _ ≤ (X i : MvPolynomial (Fin 13) (ZMod 2)).totalDegree +
      (X j + X k + X l).totalDegree := totalDegree_mul _ _
    _ ≤ 2 := by
      exact (Nat.add_le_add (tdXLeOne i) (tdLinearTripleLeOne j k l)).trans
        (by decide : 1 + 1 ≤ 2)

theorem nativeSource_totalDegree_le_two : nonlinearCertificate.totalDegree ≤ 2 := by
  unfold nonlinearCertificate
  have h1 : (X 4 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 := by simp
  have h2 : (X 4 * X 8 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 :=
    tdProductXXLeTwo 4 8
  have hy : (X 1 * (X 4 + X 5 + X 6) : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 :=
    tdVariableTimesTripleLeTwo 1 4 5 6
  have hv : (X 3 * (X 4 + X 7 + X 10) : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 :=
    tdVariableTimesTripleLeTwo 3 4 7 10
  have ht : (X 8 + X 9 + X 11 + X 12 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 2 := by
    apply tdAddLe
    · apply tdAddLe
      · apply tdAddLe <;> simp
      · simp
    · simp
  have h12 := tdAddLe (X 4 : MvPolynomial (Fin 13) (ZMod 2)) (X 4 * X 8) h1 h2
  have h123 := tdAddLe (X 4 + X 4 * X 8 : MvPolynomial (Fin 13) (ZMod 2))
    (X 1 * (X 4 + X 5 + X 6)) h12 hy
  have h1234 := tdAddLe
    (X 4 + X 4 * X 8 + X 1 * (X 4 + X 5 + X 6) :
      MvPolynomial (Fin 13) (ZMod 2))
    (X 3 * (X 4 + X 7 + X 10)) h123 hv
  exact tdAddLe
    (X 4 + X 4 * X 8 + X 1 * (X 4 + X 5 + X 6) +
      X 3 * (X 4 + X 7 + X 10))
    (X 8 + X 9 + X 11 + X 12) h1234 ht

theorem degreeThreeSource_totalDegree_le_three :
    linearCertificate.totalDegree ≤ 3 := by
  unfold linearCertificate
  have h4 : (X 4 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by simp
  have h25 : (X 2 * X 5 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by
    exact le_trans (tdProductXXLeTwo 2 5) (by decide : 2 ≤ 3)
  have h6 : (X 6 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by simp
  have h07 : (X 0 * X 7 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by
    exact le_trans (tdProductXXLeTwo 0 7) (by decide : 2 ≤ 3)
  have h028 : ((X 0 * X 2) * X 8 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 :=
    tdProductXXXLeThree 0 2 8
  have h09 : (X 0 * X 9 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by
    exact le_trans (tdProductXXLeTwo 0 9) (by decide : 2 ≤ 3)
  have h10 : (X 10 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by simp
  have h211 : (X 2 * X 11 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by
    exact le_trans (tdProductXXLeTwo 2 11) (by decide : 2 ≤ 3)
  have h12 : (X 12 : MvPolynomial (Fin 13) (ZMod 2)).totalDegree ≤ 3 := by simp
  have h1 := tdAddLe (X 4 : MvPolynomial (Fin 13) (ZMod 2)) (X 2 * X 5) h4 h25
  have h2 := tdAddLe (X 4 + X 2 * X 5 : MvPolynomial (Fin 13) (ZMod 2)) (X 6) h1 h6
  have h3 := tdAddLe (X 4 + X 2 * X 5 + X 6 : MvPolynomial (Fin 13) (ZMod 2))
    (X 0 * X 7) h2 h07
  have h4' := tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 : MvPolynomial (Fin 13) (ZMod 2))
    ((X 0 * X 2) * X 8) h3 h028
  have h5 := tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 + (X 0 * X 2) * X 8 :
      MvPolynomial (Fin 13) (ZMod 2))
    (X 0 * X 9) h4' h09
  have h6' := tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 + (X 0 * X 2) * X 8 + X 0 * X 9 :
      MvPolynomial (Fin 13) (ZMod 2))
    (X 10) h5 h10
  have h7 := tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 + (X 0 * X 2) * X 8 + X 0 * X 9 + X 10 :
      MvPolynomial (Fin 13) (ZMod 2))
    (X 2 * X 11) h6' h211
  exact tdAddLe
    (X 4 + X 2 * X 5 + X 6 + X 0 * X 7 + (X 0 * X 2) * X 8 +
      X 0 * X 9 + X 10 + X 2 * X 11)
    (X 12) h7 h12

theorem two_eq_zero : (2 : Original) = 0 := by
  have h : (1 : Original) + 1 = 0 := by
    apply MvPolynomial.ext
    intro d
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_zero]
    exact ZModModule.add_self _
  calc
    (2 : Original) = 1 + 1 := by norm_num
    _ = 0 := h

theorem three_eq_one : (3 : Original) = 1 := by
  calc
    (3 : Original) = 2 + 1 := by norm_num
    _ = 1 := by rw [two_eq_zero]; simp

theorem four_eq_zero : (4 : Original) = 0 := by
  calc
    (4 : Original) = 2 + 2 := by norm_num
    _ = 0 := by rw [two_eq_zero]; simp

end CartesianSlots

theorem solution :
    MvPolynomial.aeval CartesianSlots.zeroSlots CartesianSlots.nonlinearCertificate = 0 ∧
    MvPolynomial.aeval CartesianSlots.originalSlots CartesianSlots.nonlinearCertificate = 1 ∧
    CartesianSlots.nonlinearCertificate.totalDegree ≤ 2 ∧
    MvPolynomial.aeval CartesianSlots.zeroSlots CartesianSlots.linearCertificate = 0 ∧
    MvPolynomial.aeval CartesianSlots.originalSlots CartesianSlots.linearCertificate = 1 ∧
    CartesianSlots.linearCertificate.totalDegree ≤ 3 := by
  refine ⟨?_, ?_, CartesianSlots.nativeSource_totalDegree_le_two,
    ?_, ?_, CartesianSlots.degreeThreeSource_totalDegree_le_three⟩
  · simp [CartesianSlots.nonlinearCertificate, CartesianSlots.zeroSlots]
  · simp [CartesianSlots.nonlinearCertificate, CartesianSlots.originalSlots]
    ring_nf
    simp [CartesianSlots.two_eq_zero, CartesianSlots.three_eq_one, CartesianSlots.four_eq_zero]
  · simp [CartesianSlots.linearCertificate, CartesianSlots.zeroSlots]
  · simp [CartesianSlots.linearCertificate, CartesianSlots.originalSlots]
    ring_nf
    simp [CartesianSlots.two_eq_zero, CartesianSlots.four_eq_zero]

#print axioms solution
