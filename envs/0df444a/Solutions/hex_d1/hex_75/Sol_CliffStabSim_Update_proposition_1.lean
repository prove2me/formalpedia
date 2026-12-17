-- Prove2me | solution 1 for CliffStabSim.Update.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:13:48.508832+00:00
-- url     : https://prove2.me/submissions/bd1c5ad8-36aa-4413-b1ab-7edd274cde70

import Mathlib
import Definitions.hex_8c.hex_f0.Def_CliffStabSim_Update_Pauli

open Matrix
open CliffStabSim.Update
open scoped ComplexOrder

namespace A4Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(-1)^{val a}` for `a ∈ F₂`. -/
noncomputable def sg (a : ZMod 2) : ℂ := (-1 : ℂ) ^ (ZMod.val a)

lemma val_one2 : ZMod.val (1 : ZMod 2) = 1 := rfl

lemma sg_zero : sg 0 = 1 := by simp [sg]

lemma sg_one : sg 1 = -1 := by simp [sg, val_one2]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [sg_zero]
  · simp [sg_zero, sg_one]
  · simp [sg_zero, sg_one]
  · rw [show (1 + 1 : ZMod 2) = 0 by decide, sg_zero, sg_one]; norm_num

lemma sg_cases (a : ZMod 2) : sg a = 1 ∨ sg a = -1 := by
  rcases zmod2_cases a with rfl | rfl
  · left; exact sg_zero
  · right; exact sg_one

lemma star_sg (a : ZMod 2) : star (sg a) = sg a := by
  rcases sg_cases a with h | h <;> rw [h] <;> simp

lemma pZ_eq (z : ι → ZMod 2) :
    GoodQLTC.pauliZ z = Matrix.diagonal (fun b => sg (z ⬝ᵥ b)) := by
  ext b' b
  by_cases h : b' = b
  · subst h; simp [GoodQLTC.pauliZ, sg]
  · simp [GoodQLTC.pauliZ, h]

omit [Fintype ι] [DecidableEq ι] in
lemma add_self_fn (x : ι → ZMod 2) : x + x = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x i = t
  fin_cases t <;> rfl

lemma pX_mul (x y : ι → ZMod 2) :
    GoodQLTC.pauliX x * GoodQLTC.pauliX y = GoodQLTC.pauliX (x + y) := by
  ext b' b
  simp only [GoodQLTC.pauliX, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (b + y)]
  simp only [Finset.mem_univ, if_true]
  rw [add_assoc, add_comm y x]

lemma pX_zero : GoodQLTC.pauliX (0 : ι → ZMod 2) = 1 := by
  ext b' b
  simp [GoodQLTC.pauliX, Matrix.one_apply]

lemma pZ_zero : GoodQLTC.pauliZ (0 : ι → ZMod 2) = 1 := by
  rw [pZ_eq]
  simp [sg]

lemma pX_mul_self (x : ι → ZMod 2) : GoodQLTC.pauliX x * GoodQLTC.pauliX x = 1 := by
  rw [pX_mul, add_self_fn, pX_zero]

lemma pZ_mul (z w : ι → ZMod 2) :
    GoodQLTC.pauliZ z * GoodQLTC.pauliZ w = GoodQLTC.pauliZ (z + w) := by
  rw [pZ_eq, pZ_eq, pZ_eq, Matrix.diagonal_mul_diagonal]
  congr 1
  ext b
  rw [add_dotProduct, sg_add]

lemma pZ_mul_self (z : ι → ZMod 2) : GoodQLTC.pauliZ z * GoodQLTC.pauliZ z = 1 := by
  rw [pZ_mul, add_self_fn, pZ_zero]

lemma pX_ct (x : ι → ZMod 2) : (GoodQLTC.pauliX x)ᴴ = GoodQLTC.pauliX x := by
  ext b' b
  simp only [GoodQLTC.pauliX, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : b' = b + x
  · have h2 : b = b' + x := by rw [h, add_assoc, add_self_fn, add_zero]
    rw [if_pos h2, if_pos h, star_one]
  · have h2 : ¬ b = b' + x := by
      intro h2; apply h; rw [h2, add_assoc, add_self_fn, add_zero]
    rw [if_neg h2, if_neg h, star_zero]

lemma pZ_ct (z : ι → ZMod 2) : (GoodQLTC.pauliZ z)ᴴ = GoodQLTC.pauliZ z := by
  rw [pZ_eq, Matrix.diagonal_conjTranspose]
  congr 1
  ext b
  simp [star_sg]

lemma pZ_pX (z x : ι → ZMod 2) :
    GoodQLTC.pauliZ z * GoodQLTC.pauliX x
      = sg (z ⬝ᵥ x) • (GoodQLTC.pauliX x * GoodQLTC.pauliZ z) := by
  rw [pZ_eq]
  ext b' b
  rw [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [GoodQLTC.pauliX, Matrix.of_apply, smul_eq_mul]
  by_cases h : b' = b + x
  · subst h
    rw [dotProduct_add, sg_add]
    simp only [if_true]
    ring
  · simp [h]

variable {n : ℕ}

lemma pXZ_mul_ct (x z : Fin n → ZMod 2) : pauliXZ x z * (pauliXZ x z)ᴴ = 1 := by
  unfold pauliXZ
  rw [Matrix.conjTranspose_mul, pX_ct, pZ_ct, Matrix.mul_assoc,
    ← Matrix.mul_assoc (GoodQLTC.pauliZ z), pZ_mul_self, Matrix.one_mul, pX_mul_self]

lemma pXZ_mul (x z y w : Fin n → ZMod 2) :
    pauliXZ x z * pauliXZ y w = sg (z ⬝ᵥ y) • pauliXZ (x + y) (z + w) := by
  unfold pauliXZ
  calc GoodQLTC.pauliX x * GoodQLTC.pauliZ z * (GoodQLTC.pauliX y * GoodQLTC.pauliZ w)
      = GoodQLTC.pauliX x * (GoodQLTC.pauliZ z * GoodQLTC.pauliX y) * GoodQLTC.pauliZ w := by
        simp only [Matrix.mul_assoc]
    _ = GoodQLTC.pauliX x * (sg (z ⬝ᵥ y) • (GoodQLTC.pauliX y * GoodQLTC.pauliZ z))
          * GoodQLTC.pauliZ w := by rw [pZ_pX]
    _ = sg (z ⬝ᵥ y) • ((GoodQLTC.pauliX x * GoodQLTC.pauliX y)
          * (GoodQLTC.pauliZ z * GoodQLTC.pauliZ w)) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = sg (z ⬝ᵥ y) • (GoodQLTC.pauliX (x + y) * GoodQLTC.pauliZ (z + w)) := by
        rw [pX_mul, pZ_mul]

lemma pXZ_sq (x z : Fin n → ZMod 2) : pauliXZ x z * pauliXZ x z = sg (z ⬝ᵥ x) • 1 := by
  rw [pXZ_mul, add_self_fn, add_self_fn]
  unfold pauliXZ
  rw [pX_zero, pZ_zero, Matrix.one_mul]

lemma I_pow_star_mul (k : ℕ) : star (Complex.I ^ k) * Complex.I ^ k = 1 := by
  rw [star_pow, ← mul_pow]
  have : star Complex.I * Complex.I = 1 := by
    rw [Complex.star_def, Complex.conj_I]; simp
  rw [this, one_pow]

lemma pauli_mul_ct {E : Op n} (hE : IsPauli E) : E * Eᴴ = 1 := by
  obtain ⟨k, x, z, rfl⟩ := hE
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_mul_ct,
    mul_comm, I_pow_star_mul, one_smul]

lemma sign_mul {s t : ℂ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    s * t = 1 ∨ s * t = -1 := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num

lemma pauli_sq {E : Op n} (hE : IsPauli E) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ E * E = s • 1 := by
  obtain ⟨k, x, z, rfl⟩ := hE
  refine ⟨Complex.I ^ k * Complex.I ^ k * sg (z ⬝ᵥ x), ?_, ?_⟩
  · have h1 : Complex.I ^ k * Complex.I ^ k = (-1) ^ k := by
      rw [← mul_pow, Complex.I_mul_I]
    rw [h1]
    exact sign_mul (neg_one_pow_eq_or ℂ k) (sg_cases _)
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_sq, smul_smul]

lemma pauli_comm {P Q : Op n} (hP : IsPauli P) (hQ : IsPauli Q) :
    ∃ u : ℂ, (u = 1 ∨ u = -1) ∧ P * Q = u • (Q * P) := by
  obtain ⟨a, x, z, rfl⟩ := hP
  obtain ⟨b, y, w, rfl⟩ := hQ
  refine ⟨sg (z ⬝ᵥ y) * sg (w ⬝ᵥ x), sign_mul (sg_cases _) (sg_cases _), ?_⟩
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pXZ_mul]
  rw [add_comm y x, add_comm w z]
  have hw : sg (w ⬝ᵥ x) * sg (w ⬝ᵥ x) = 1 := by
    rcases sg_cases (w ⬝ᵥ x) with h | h <;> rw [h] <;> norm_num
  congr 1
  linear_combination (-(Complex.I ^ a * Complex.I ^ b * sg (z ⬝ᵥ y))) * hw

lemma isPauli_one : IsPauli (1 : Op n) :=
  ⟨0, 0, 0, by simp [pauliXZ, pX_zero, pZ_zero]⟩

lemma clifford_unitary {C : Op n} (hC : IsClifford C) : C * Cᴴ = 1 := by
  have hQ := hC 1 isPauli_one
  rw [Matrix.mul_one] at hQ
  have hQh : (C * Cᴴ)ᴴ = C * Cᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQQ : (C * Cᴴ) * (C * Cᴴ) = 1 := by
    have := pauli_mul_ct hQ
    rwa [hQh] at this
  have hpsd : (C * Cᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
  have hpd : (1 + C * Cᴴ).PosDef := Matrix.PosDef.one.add_posSemidef hpsd
  have hunit : IsUnit (1 + C * Cᴴ) := hpd.isUnit
  have h0 : (1 + C * Cᴴ) * (1 - C * Cᴴ) = 0 := by
    have : (1 + C * Cᴴ) * (1 - C * Cᴴ) = 1 - (C * Cᴴ) * (C * Cᴴ) := by noncomm_ring
    rw [this, hQQ, sub_self]
  have h1 := hunit.mul_right_eq_zero.mp h0
  exact (sub_eq_zero.mp h1).symm

/-- A Pauli operator equals `s` times its adjoint for a sign `s`. -/
lemma pauli_ct_eq {E : Op n} (hE : IsPauli E) : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ Eᴴ = s • E := by
  obtain ⟨s, hs, hsq⟩ := pauli_sq hE
  refine ⟨s, hs, ?_⟩
  have hEE : Eᴴ * E = 1 := mul_eq_one_comm.mp (pauli_mul_ct hE)
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : E * (s • E) = 1 := by rw [Matrix.mul_smul, hsq, smul_smul, hss, one_smul]
  calc Eᴴ = Eᴴ * (E * (s • E)) := by rw [h1, Matrix.mul_one]
    _ = (Eᴴ * E) * (s • E) := by rw [Matrix.mul_assoc]
    _ = s • E := by rw [hEE, Matrix.one_mul]

end A4Pauli

open A4Pauli in
theorem solution {n : ℕ} (C E : Op n) (hC : IsClifford C) (hE : IsPauli E)
    (hinv : C * E * Cᴴ = Cᴴ * E * C ∨ C * E * Cᴴ = -(Cᴴ * E * C)) :
    C * gcomm E C = gcomm E C * C ∨ C * gcomm E C = -(gcomm E C * C) := by
  have hCC : C * Cᴴ = 1 := clifford_unitary hC
  have hCC' : Cᴴ * C = 1 := mul_eq_one_comm.mp hCC
  have hP : IsPauli (C * E * Cᴴ) := hC E hE
  -- Step 1: conjugating twice by `C` gives `± E`.
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ C * C * E * Cᴴ * Cᴴ = s • E := by
    rcases hinv with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      calc C * C * E * Cᴴ * Cᴴ = C * (C * E * Cᴴ) * Cᴴ := by simp only [Matrix.mul_assoc]
        _ = C * (Cᴴ * E * C) * Cᴴ := by rw [h]
        _ = (C * Cᴴ) * E * (C * Cᴴ) := by simp only [Matrix.mul_assoc]
        _ = (1 : ℂ) • E := by rw [hCC, Matrix.one_mul, Matrix.mul_one, one_smul]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      calc C * C * E * Cᴴ * Cᴴ = C * (C * E * Cᴴ) * Cᴴ := by simp only [Matrix.mul_assoc]
        _ = C * (-(Cᴴ * E * C)) * Cᴴ := by rw [h]
        _ = -((C * Cᴴ) * E * (C * Cᴴ)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (-1 : ℂ) • E := by rw [hCC, Matrix.one_mul, Matrix.mul_one, neg_one_smul]
  have hsr : star s = s := by rcases hs with rfl | rfl <;> simp
  -- Its adjoint: `C C E† C† C† = s E†`.
  have hs3 : C * C * Eᴴ * Cᴴ * Cᴴ = s • Eᴴ := by
    have := congrArg Matrix.conjTranspose hs2
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, hsr] at this
    rw [← this]
    simp only [Matrix.mul_assoc]
  -- Step 2: `C [E, C] C† = s (C E C†) E†` and `[E, C] = E (C E C†)†`.
  have hconj : C * gcomm E C * Cᴴ = s • ((C * E * Cᴴ) * Eᴴ) := by
    rw [← Matrix.mul_smul, ← hs3]
    unfold gcomm
    calc C * (E * C * Eᴴ * Cᴴ) * Cᴴ = C * E * (Cᴴ * C) * C * Eᴴ * Cᴴ * Cᴴ := by
          rw [hCC', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = C * E * Cᴴ * (C * C * Eᴴ * Cᴴ * Cᴴ) := by simp only [Matrix.mul_assoc]
  have hg : gcomm E C = E * (C * E * Cᴴ)ᴴ := by
    unfold gcomm
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  -- Step 3: for Paulis `P = C E C†` and `E`, `P E† = t E P†` with a sign `t`.
  obtain ⟨ε, hε, hEct⟩ := pauli_ct_eq hE
  obtain ⟨π, hπ, hPct⟩ := pauli_ct_eq hP
  obtain ⟨u, hu, hPE⟩ := pauli_comm hP hE
  have hππ : π * π = 1 := by rcases hπ with rfl | rfl <;> norm_num
  have hkey : (C * E * Cᴴ) * Eᴴ = (ε * u * π) • (E * (C * E * Cᴴ)ᴴ) := by
    rw [hEct, hPct, Matrix.mul_smul, hPE, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    rw [mul_assoc (ε * u) π π, hππ, mul_one]
  -- Conclusion.
  have hsign : s * (ε * u * π) = 1 ∨ s * (ε * u * π) = -1 :=
    sign_mul hs (sign_mul (sign_mul hε hu) hπ)
  have hfinal : C * gcomm E C = (s * (ε * u * π)) • (gcomm E C * C) := by
    calc C * gcomm E C = (C * gcomm E C * Cᴴ) * C := by
          rw [Matrix.mul_assoc, hCC', Matrix.mul_one]
      _ = (s * (ε * u * π)) • (gcomm E C * C) := by
          rw [hconj, hkey, ← hg, smul_smul, Matrix.smul_mul]
  rcases hsign with h | h
  · left; rw [hfinal, h, one_smul]
  · right; rw [hfinal, h, neg_one_smul]
