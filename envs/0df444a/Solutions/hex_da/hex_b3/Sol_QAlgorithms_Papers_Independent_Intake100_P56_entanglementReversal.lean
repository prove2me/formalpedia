-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P56.entanglementReversal
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:43:47.129479+00:00
-- url     : https://prove2.me/submissions/68623bf2-c8a3-4d62-ac61-ec1de31ac22f

import Definitions.hex_a4.hex_2b.Def_QAlgorithms_Papers_Independent_Intake100_P56

noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

open MeasureTheory Filter

open QAlgorithms QAlgorithms.Papers.Independent.Intake100.P56

attribute [local instance] Classical.propDecidable Classical.decEq

def om (d : ℕ) (x e : Fin d) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) * (e.val : ℂ) / (d : ℂ))

def KK (d : ℕ) (s : RocketLabel d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun i j => (s.2 : Matrix (Fin d) (Fin d) ℂ) j.2 i.2 * om d i.1 j.2 *
    (s.1 : Matrix (Fin d) (Fin d) ℂ) i.1 j.1

def XX (d : ℕ) (rho : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun i j => rho i.1 j.1 * (if i.2 = j.2 then (d : ℂ)⁻¹ else 0)

lemma out_eq (d : ℕ) (hd : 0 < d) (s : RocketLabel d)
    (rho : Matrix (Fin d) (Fin d) ℂ) :
    rocketAssistedOutput d hd s rho = KK d s * XX d rho * (KK d s)ᴴ := by
  have hs : ((↑(√(d:ℝ)) : ℂ))⁻¹ * (starRingEnd ℂ) ((↑(√(d:ℝ)) : ℂ))⁻¹ = (d : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  ext ⟨b1, b2⟩ ⟨c1, c2⟩
  simp only [rocketAssistedOutput, rocketDilation, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    pureDensity, finiteMaxEntangled, controlledPhase, Fintype.sum_prod_type, Matrix.of_apply, KK, XX,
    Matrix.conjTranspose_apply, Fintype.card_fin, PiLp.toLp_apply]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Prod.mk.injEq, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
  rw [← hs]
  simp only [om, star_mul', map_mul, RCLike.star_def]
  ring

lemma cp_unitary (d : ℕ) : (controlledPhase d)ᴴ * controlledPhase d = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, controlledPhase]
  simp only [apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp only [if_true]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (x.1.val : ℂ) * (x.2.val : ℂ) / (d : ℂ) =
        ((2 * Real.pi * x.1.val * x.2.val / d : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, RCLike.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    simp
  · simp [h, Ne.symm h]

lemma KK_eq (d : ℕ) (s : RocketLabel d) :
    KK d s = Matrix.kronecker 1 (s.2 : Matrix (Fin d) (Fin d) ℂ).transpose * controlledPhase d *
        Matrix.kronecker (s.1 : Matrix (Fin d) (Fin d) ℂ) 1 := by
  ext ⟨x, y⟩ ⟨a, f⟩
  simp [KK, om, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply, controlledPhase,
    Fintype.sum_prod_type, Matrix.one_apply]

lemma kmul {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.kronecker A C * Matrix.kronecker B D = Matrix.kronecker (A * B) (C * D) :=
  (Matrix.mul_kronecker_mul A B C D).symm

lemma k11 {n : ℕ} :
    Matrix.kronecker (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) =
      (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :=
  Matrix.one_kronecker_one

lemma RK (d : ℕ) (s : RocketLabel d) : recoveryUnitary d s * KK d s = 1 := by
  have hU : (s.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * (s.1 : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp s.1.2
  have hV : (s.2 : Matrix (Fin d) (Fin d) ℂ) * (s.2 : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp s.2.2
  have hW : ((s.2 : Matrix (Fin d) (Fin d) ℂ).transpose)ᴴ * (s.2 : Matrix (Fin d) (Fin d) ℂ).transpose = 1 := by
    have : ((s.2 : Matrix (Fin d) (Fin d) ℂ).transpose)ᴴ = ((s.2 : Matrix (Fin d) (Fin d) ℂ)ᴴ).transpose := by
      ext i j; simp [Matrix.transpose_apply, Matrix.conjTranspose_apply]
    rw [this, ← Matrix.transpose_mul, hV, Matrix.transpose_one]
  rw [KK_eq, recoveryUnitary]
  calc _ = Matrix.kronecker ((s.1 : Matrix (Fin d) (Fin d) ℂ)ᴴ) (1 : Matrix (Fin d) (Fin d) ℂ) *
        (controlledPhase d)ᴴ *
        (Matrix.kronecker (1 * 1) (((s.2 : Matrix (Fin d) (Fin d) ℂ).transpose)ᴴ *
          (s.2 : Matrix (Fin d) (Fin d) ℂ).transpose)) * controlledPhase d *
        Matrix.kronecker (s.1 : Matrix (Fin d) (Fin d) ℂ) 1 := by
          rw [← kmul]; simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hW, Matrix.mul_one, k11, Matrix.mul_one, Matrix.mul_assoc
        (Matrix.kronecker _ _), cp_unitary, Matrix.mul_one, kmul, hU,
        Matrix.mul_one, k11]

theorem solution (d : ℕ) (hd : 0 < d) (s : RocketLabel d)
    (rho : Matrix (Fin d) (Fin d) ℂ) (hrho : IsDensityMatrix rho) :
    rocketRecovery d s (rocketAssistedOutput d hd s rho) = rho := by
  have hRK := RK d s
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [rocketRecovery, out_eq d hd s rho]
  have : recoveryUnitary d s * (KK d s * XX d rho * (KK d s)ᴴ) * (recoveryUnitary d s)ᴴ =
      XX d rho := by
    calc _ = (recoveryUnitary d s * KK d s) * XX d rho * (recoveryUnitary d s * KK d s)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hRK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [this]
  ext i j
  simp [traceRight, XX, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  field_simp
