-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P46.example3_6_first
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:55:48.562814+00:00
-- url     : https://prove2.me/submissions/f4d2553b-a418-4791-b340-1ef4d9384876

import Definitions.hex_7a.hex_2d.Def_QAlgorithms_Papers_Independent_Extend50_P46

noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

namespace PtmEx36

open QAlgorithms QAlgorithms.Stabilizer QAlgorithms.Papers.Independent.Extend50.P46

def tens {n : ℕ} (f : Fin n → Matrix Bool Bool ℂ) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun y z => ∏ q, f q (y q) (z q)

lemma tens_mul {n : ℕ} (f g : Fin n → Matrix Bool Bool ℂ) :
    tens f * tens g = tens (fun q => f q * g q) := by
  ext y z
  simp only [tens, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

lemma tens_trace {n : ℕ} (f : Fin n → Matrix Bool Bool ℂ) :
    (tens f).trace = ∏ q, (f q).trace := by
  simp only [tens, Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma tens_conjTranspose {n : ℕ} (f : Fin n → Matrix Bool Bool ℂ) :
    (tens f)ᴴ = tens (fun q => (f q)ᴴ) := by
  ext y z
  simp [tens, Matrix.conjTranspose_apply]

lemma tens_one {n : ℕ} : tens (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext y z
  simp only [tens, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

lemma pauliOps_eq {n : ℕ} (A : Fin n → Pauli) : pauliOps A = tens (fun q => (A q).mat) := by
  ext y z
  simp [pauliOps, PauliString.toMatrix, tens]

lemma mat_herm (p : Pauli) : p.matᴴ = p.mat := by
  cases p <;> ext a b <;> cases a <;> cases b <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

lemma mat_mul_self (p : Pauli) : p.mat * p.mat = 1 := by
  cases p <;> ext a b <;> cases a <;> cases b <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.mul_apply]

lemma mat_trace_mul (p r : Pauli) : (p.mat * r.mat).trace = if p = r then 2 else 0 := by
  cases p <;> cases r <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply] <;>
    norm_num

lemma pauliOps_herm {n : ℕ} (A : Fin n → Pauli) : (pauliOps A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [pauliOps_eq, tens_conjTranspose]
  simp [mat_herm]

lemma pauliOps_sq {n : ℕ} (A : Fin n → Pauli) : pauliOps A * pauliOps A = 1 := by
  rw [pauliOps_eq, tens_mul]
  simp [mat_mul_self, tens_one]

lemma pauliOps_I {n : ℕ} : pauliOps (fun _ : Fin n => Pauli.I) = 1 := by
  rw [pauliOps_eq]
  exact tens_one

lemma trace_pauliOps_mul {n : ℕ} (B A : Fin n → Pauli) :
    (pauliOps B * pauliOps A).trace = if B = A then (2 : ℂ) ^ n else 0 := by
  rw [pauliOps_eq, pauliOps_eq, tens_mul, tens_trace]
  simp only [mat_trace_mul]
  by_cases h : B = A
  · subst h; simp
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

lemma main {n : ℕ} (A : ErrorMitigation.PauliIndex n) (hA : A ≠ (fun _ => .I))
    (s : ℂ) (hs : s = 1 ∨ s = -1) :
    let ρ : Matrix (Qubits n) (Qubits n) ℂ := (((2 : ℝ)^n)⁻¹ : ℂ) • (1 + s • pauliOps A)
    let P : Matrix (Qubits n) (Qubits n) ℂ := (1/2 : ℂ) • (1 + s • pauliOps A)
    IsDensityMatrix ρ ∧
    supportCount (ErrorMitigation.pauliStateVector ρ) = 2 ∧
    P.IsHermitian ∧ P * P = P ∧
    ρ = ((2 : ℂ) / (2 : ℂ)^n) • P ∧
    LinearMap.range (Matrix.toLin' P) =
      LinearMap.ker (Matrix.toLin' (pauliOps A - s • (1 : Matrix (Qubits n) (Qubits n) ℂ))) := by
  intro ρ P
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsstar : star s = s := by rcases hs with rfl | rfl <;> simp
  have hsq := pauliOps_sq A
  have hPh : P.IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [P, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      (pauliOps_herm A).eq, hsstar]
    congr 1
    simp
  have hPP : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, hsq, smul_smul, smul_add]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [show s ^ 2 = s * s by ring, hss]
    ring
  have hρP : ρ = ((2 : ℂ) / (2 : ℂ)^n) • P := by
    simp only [ρ, P, smul_smul]
    congr 1
    push_cast
    field_simp
  have hpsd : P.PosSemidef := by
    have : P = Pᴴ * P := by rw [hPh.eq, hPP]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have hcard : (Fintype.card (Qubits n) : ℂ) = 2 ^ n := by simp
  have htrA : (pauliOps A).trace = 0 := by
    have := trace_pauliOps_mul (fun _ => Pauli.I) A
    rw [pauliOps_I, Matrix.one_mul, if_neg (Ne.symm hA)] at this
    exact this
  have hsv : ∀ B, ErrorMitigation.pauliStateVector ρ B =
      (if B = (fun _ => Pauli.I) then 1 else 0) + (if B = A then s.re else 0) := by
    intro B
    simp only [ErrorMitigation.pauliStateVector, ρ, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      Matrix.trace_smul, Matrix.trace_add, trace_pauliOps_mul]
    have h1 : (pauliOps B).trace = if B = (fun _ => Pauli.I) then (2 : ℂ) ^ n else 0 := by
      have := trace_pauliOps_mul B (fun _ => Pauli.I)
      rwa [pauliOps_I, Matrix.mul_one] at this
    rw [h1]
    split_ifs <;> simp only [smul_eq_mul, add_zero, zero_add, mul_zero] <;> push_cast <;>
      simp [mul_add, mul_left_comm _ s]
  refine ⟨⟨?_, ?_⟩, ?_, hPh, hPP, hρP, ?_⟩
  · rw [hρP]
    refine hpsd.smul ?_
    have : (2 : ℂ) / 2 ^ n = (((2 : ℝ) / 2 ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.zero_le_real]
    positivity
  · simp only [ρ, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htrA, hcard,
      smul_eq_mul, mul_zero, add_zero]
    push_cast
    field_simp
  · have hsre : s.re ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    unfold supportCount
    rw [show (Finset.univ.filter fun B => ErrorMitigation.pauliStateVector ρ B ≠ 0) =
        {(fun _ => Pauli.I), A} by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsv, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases h1 : B = (fun _ => Pauli.I)
      · subst h1; simp [Ne.symm hA]
      · by_cases h2 : B = A
        · subst h2; simp [h1, hsre]
        · simp [h1, h2]]
    exact Finset.card_pair (Ne.symm hA)
  · have hdecomp : P = 1 + (s / 2) • (pauliOps A - s • 1) := by
      ext i j
      simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf
      rw [show s ^ 2 = s * s by ring, hss]
      ring
    have hann : (pauliOps A - s • 1) * P = 0 := by
      simp only [P, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_one, hsq, smul_add, smul_sub, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
      ring_nf
      rw [show s ^ 2 = s * s by ring, hss]
      ring
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.toLin'_apply]
    constructor
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVec_mulVec, hann, Matrix.zero_mulVec]
    · intro hv
      refine ⟨v, ?_⟩
      rw [hdecomp, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hv, smul_zero,
        add_zero]

end PtmEx36

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P46 in
theorem solution {n : ℕ} (A : ErrorMitigation.PauliIndex n) (hA : A ≠ (fun _ => .I))
    (minus : Bool) :
    IsDensityMatrix (eigenspaceState A minus) ∧
    supportCount (ErrorMitigation.pauliStateVector (eigenspaceState A minus)) = 2 ∧
    let P : (Matrix (Qubits n) (Qubits n) ℂ) := (1/2 : ℂ) •
      (1 + (if minus then (-1 : ℂ) else 1) • pauliOps A)
    P.IsHermitian ∧ P * P = P ∧
    eigenspaceState A minus = ((2 : ℂ) / (2 : ℂ)^n) • P ∧
    LinearMap.range (Matrix.toLin' P) =
      LinearMap.ker (Matrix.toLin'
        (pauliOps A - (if minus then (-1 : ℂ) else 1) • (1 : (Matrix (Qubits n) (Qubits n) ℂ)))) :=
  PtmEx36.main A hA _ (by cases minus <;> simp)
