-- Prove2me | solution 1 for CollectiveDFS.base_three
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T00:46:39.346456+00:00
-- url     : https://prove2.me/submissions/b387cfab-e754-46b8-8927-0b403635288c

import Mathlib
import Definitions.hex_68.hex_6d.Def_CollectiveDFS_SectorUniversal
import Theorems.hex_4b.hex_82.Thm_CollectiveDFS_casimir_eq_exchange
import Theorems.hex_ca.hex_08.Thm_CollectiveDFS_dfs_finrank

attribute [local instance 100] LieRing.ofAssociativeRing

open QAlgorithms CollectiveDFS
open scoped Matrix

namespace BaseThreeAux

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (M * N) ψ = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N ψ) := by
  ext x
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) ψ = ψ := by
  ext x
  simp

private lemma exchange_comm_wires {n : ℕ} (a b : Fin n) : exchange a b = exchange b a := by
  ext x y
  simp [exchange, Equiv.swap_comm]

private lemma exchange_isHermitian {n : ℕ} (a b : Fin n) : (exchange a b).IsHermitian := by
  change (exchange a b)ᴴ = exchange a b
  ext x y
  simp only [Matrix.conjTranspose_apply, exchange, Matrix.of_apply]
  have hiff : (y = x ∘ Equiv.swap a b) ↔ (x = y ∘ Equiv.swap a b) := by
    constructor <;> intro h <;> subst h <;> ext i <;> simp
  by_cases h : x = y ∘ Equiv.swap a b
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, star_zero]

private lemma exchange_mul_self {n : ℕ} (a b : Fin n) : exchange a b * exchange a b = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (x ∘ Equiv.swap a b)]
  · have h1 : x = (x ∘ Equiv.swap a b) ∘ Equiv.swap a b := by ext i; simp
    have h2 : (x ∘ Equiv.swap a b = y ∘ Equiv.swap a b) ↔ x = y := by
      constructor
      · intro h; ext i; have := congrFun h (Equiv.swap a b i); simpa using this
      · intro h; subst h; rfl
    simp only [exchange, Matrix.of_apply, if_pos h1, one_mul]
    by_cases hxy : x = y
    · rw [if_pos (h2.mpr hxy), if_pos hxy]
    · rw [if_neg (fun hc => hxy (h2.mp hc)), if_neg hxy]
  · intro z _ hz
    have hne : x ≠ z ∘ Equiv.swap a b := by
      intro h; apply hz; subst h; ext i; simp
    simp [exchange, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exchange_norm {n : ℕ} (a b : Fin n) (ψ : EuclideanSpace ℂ (Qubits n)) :
    ‖Matrix.toEuclideanLin (exchange a b) ψ‖ = ‖ψ‖ := by
  have hinner : inner ℂ (Matrix.toEuclideanLin (exchange a b) ψ)
      (Matrix.toEuclideanLin (exchange a b) ψ) = inner ℂ ψ ψ := by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← toEuclideanLin_mul_apply, exchange_isHermitian,
      exchange_mul_self, toEuclideanLin_one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖Matrix.toEuclideanLin (exchange a b) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    exact_mod_cast hinner
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (exchange a b) ψ), norm_nonneg ψ]

private lemma exchange_ket {n : ℕ} (a b : Fin n) (x : Qubits n) :
    Matrix.toEuclideanLin (exchange a b) (ket x) = ket (x ∘ Equiv.swap a b) := by
  ext y
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ket,
    PiLp.single_apply, exchange, Matrix.of_apply]
  rw [Finset.sum_eq_single x]
  · by_cases h : y = x ∘ Equiv.swap a b
    · simp [h]
    · simp [h]
  · intro z _ hz; simp [hz]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma trace_exchange_three (a b : Fin 3) (hab : a ≠ b) :
    (exchange a b).trace = 4 := by
  have hcard : ∀ u v : Fin 3, u ≠ v →
      (Finset.univ.filter (fun x : Qubits 3 => x = x ∘ Equiv.swap u v)).card = 4 := by
    decide
  have h : (exchange a b).trace = ∑ x : Qubits 3, if x = x ∘ Equiv.swap a b then (1 : ℂ) else 0 := by
    simp [Matrix.trace, Matrix.diag, exchange]
  rw [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard a b hab

private def E01 : Matrix (Qubits 3) (Qubits 3) ℂ := exchange (0 : Fin 3) 1
private def E02 : Matrix (Qubits 3) (Qubits 3) ℂ := exchange (0 : Fin 3) 2
private def E12 : Matrix (Qubits 3) (Qubits 3) ℂ := exchange (1 : Fin 3) 2
private def S3 : Matrix (Qubits 3) (Qubits 3) ℂ := E01 + E02 + E12
private noncomputable def Z3 : Matrix (Qubits 3) (Qubits 3) ℂ := (1 / 3 : ℂ) • (-2 • E01 + E02 + E12)
private noncomputable def X3 : Matrix (Qubits 3) (Qubits 3) ℂ := ((Real.sqrt 3 : ℂ))⁻¹ • (E02 - E12)
private noncomputable def Y3 : Matrix (Qubits 3) (Qubits 3) ℂ :=
  (1 / 2 : ℂ) • (Complex.I • (Z3 * X3 - X3 * Z3))

private lemma neg_two_smul_E01 :
    (-2 • E01 : Matrix (Qubits 3) (Qubits 3) ℂ) = (-2 : ℂ) • E01 := by
  ext x y
  simp [two_smul]
  ring

private lemma casimir_three :
    partialCasimir 3 3 = (3 / 4 : ℂ) • (1 : Matrix (Qubits 3) (Qubits 3) ℂ) + S3 := by
  have hc := CollectiveDFS.casimir_eq_exchange 3 3 (by omega) (by omega)
  have hsum : ∑ q ∈ Finset.univ.filter
      (fun q : Fin 3 × Fin 3 => (q.1 : ℕ) < 3 ∧ (q.2 : ℕ) < 3 ∧ q.1 ≠ q.2),
      exchange q.1 q.2 = (2 : ℂ) • S3 := by
    have hfilt : Finset.univ.filter
        (fun q : Fin 3 × Fin 3 => (q.1 : ℕ) < 3 ∧ (q.2 : ℕ) < 3 ∧ q.1 ≠ q.2) =
        {((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (0 : Fin 3)),
         ((0 : Fin 3), (2 : Fin 3)), ((2 : Fin 3), (0 : Fin 3)),
         ((1 : Fin 3), (2 : Fin 3)), ((2 : Fin 3), (1 : Fin 3))} := by
      decide
    rw [hfilt]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton, and_false,
      false_and]
    rw [exchange_comm_wires (1 : Fin 3) 0, exchange_comm_wires (2 : Fin 3) 0,
      exchange_comm_wires (2 : Fin 3) 1]
    simp only [S3, E01, E02, E12]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hc, hsum, smul_smul]
  have h1 : ((3 : ℕ) : ℂ) * (1 - ((3 : ℕ) : ℂ) / 4) = 3 / 4 := by norm_num
  have h2 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  rw [h1, h2, one_smul]

private lemma mem_spinSector_3_3_iff (ψ : EuclideanSpace ℂ (Qubits 3)) :
    ψ ∈ spinSector 3 3 ↔ Matrix.toEuclideanLin S3 ψ = (3 : ℂ) • ψ := by
  simp only [spinSector, casimirEigenspace, LinearMap.mem_ker, map_sub,
    LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply, casimir_three, map_add, LinearMap.add_apply, sub_eq_zero]
  constructor
  · intro h
    have h' : Matrix.toEuclideanLin S3 ψ =
        (((3 : ℂ) / 2 * ((3 : ℂ) / 2 + 1)) - (3 / 4 : ℂ)) • ψ := by
      rw [sub_smul]; exact eq_sub_of_add_eq' h
    have hnum : ((3 : ℂ) / 2 * ((3 : ℂ) / 2 + 1)) - (3 / 4 : ℂ) = 3 := by ring
    rwa [hnum] at h'
  · intro h
    rw [h, ← add_smul]
    congr 1
    ring

private lemma mem_spinSector_3_1_iff (ψ : EuclideanSpace ℂ (Qubits 3)) :
    ψ ∈ spinSector 3 1 ↔ Matrix.toEuclideanLin S3 ψ = 0 := by
  simp only [spinSector, casimirEigenspace, LinearMap.mem_ker, map_sub,
    LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    toEuclideanLin_one_apply, casimir_three, map_add, LinearMap.add_apply, sub_eq_zero]
  have hnum : ((1 : ℂ) / 2 * ((1 : ℂ) / 2 + 1)) = (3 / 4 : ℂ) := by ring
  rw [Nat.cast_one, hnum]
  constructor
  · intro h; exact add_left_cancel (a := (3 / 4 : ℂ) • ψ) (by simpa using h)
  · intro h; simp [h]

private lemma exchanges_fix_spin3 (ψ : EuclideanSpace ℂ (Qubits 3)) (hψ : ψ ∈ spinSector 3 3) :
    Matrix.toEuclideanLin E01 ψ = ψ ∧
    Matrix.toEuclideanLin E02 ψ = ψ ∧
    Matrix.toEuclideanLin E12 ψ = ψ := by
  have hS3 : Matrix.toEuclideanLin S3 ψ = (3 : ℂ) • ψ := (mem_spinSector_3_3_iff ψ).mp hψ
  have hdiff_sq : ∀ (a b : Fin 3),
      ‖ψ - Matrix.toEuclideanLin (exchange a b) ψ‖ ^ 2 =
        2 * ‖ψ‖ ^ 2 - 2 * (inner ℂ ψ (Matrix.toEuclideanLin (exchange a b) ψ)).re := by
    intro a b
    have h1 := norm_sub_sq_real ψ (Matrix.toEuclideanLin (exchange a b) ψ)
    rw [exchange_norm a b ψ] at h1
    have h2 : @inner ℝ _ _ ψ (Matrix.toEuclideanLin (exchange a b) ψ) =
        (inner ℂ ψ (Matrix.toEuclideanLin (exchange a b) ψ)).re := rfl
    rw [h2] at h1
    linarith
  have hsum0 : ‖ψ - Matrix.toEuclideanLin E01 ψ‖ ^ 2 +
      ‖ψ - Matrix.toEuclideanLin E02 ψ‖ ^ 2 +
      ‖ψ - Matrix.toEuclideanLin E12 ψ‖ ^ 2 = 0 := by
    rw [E01, E02, E12, hdiff_sq 0 1, hdiff_sq 0 2, hdiff_sq 1 2]
    have hre : (inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 3) 1) ψ)).re +
        (inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 3) 2) ψ)).re +
        (inner ℂ ψ (Matrix.toEuclideanLin (exchange (1 : Fin 3) 2) ψ)).re = 3 * ‖ψ‖ ^ 2 := by
      have hlin : inner ℂ ψ (Matrix.toEuclideanLin S3 ψ) = (3 : ℂ) * inner ℂ ψ ψ := by
        rw [hS3, inner_smul_right]
      have hsplit : inner ℂ ψ (Matrix.toEuclideanLin S3 ψ) =
          inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 3) 1) ψ) +
          inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 3) 2) ψ) +
          inner ℂ ψ (Matrix.toEuclideanLin (exchange (1 : Fin 3) 2) ψ) := by
        simp [S3, E01, E02, E12, map_add, inner_add_right]
      rw [hsplit, inner_self_eq_norm_sq_to_K] at hlin
      have hre' := congrArg Complex.re hlin
      have h3r : ((3 : ℂ) * ((‖ψ‖ : ℂ) ^ 2)).re = 3 * ‖ψ‖ ^ 2 := by
        have : (3 : ℂ) * ((‖ψ‖ : ℂ) ^ 2) = (((3 * ‖ψ‖ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      simpa [h3r] using hre'
    linarith
  have h1 : ‖ψ - Matrix.toEuclideanLin E01 ψ‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖ψ - Matrix.toEuclideanLin E01 ψ‖,
      sq_nonneg ‖ψ - Matrix.toEuclideanLin E02 ψ‖,
      sq_nonneg ‖ψ - Matrix.toEuclideanLin E12 ψ‖]
  have h2 : ‖ψ - Matrix.toEuclideanLin E02 ψ‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖ψ - Matrix.toEuclideanLin E01 ψ‖,
      sq_nonneg ‖ψ - Matrix.toEuclideanLin E02 ψ‖,
      sq_nonneg ‖ψ - Matrix.toEuclideanLin E12 ψ‖]
  have h3 : ‖ψ - Matrix.toEuclideanLin E12 ψ‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖ψ - Matrix.toEuclideanLin E01 ψ‖,
      sq_nonneg ‖ψ - Matrix.toEuclideanLin E02 ψ‖,
      sq_nonneg ‖ψ - Matrix.toEuclideanLin E12 ψ‖]
  refine ⟨?_, ?_, ?_⟩
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))).symm
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))).symm
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h3))).symm

private lemma orth_spinSector_3_1 : (spinSector 3 1)ᗮ = spinSector 3 3 := by
  have hfin := CollectiveDFS.dfs_finrank 3
  have horth : spinSector 3 3 ⟂ spinSector 3 1 :=
    hfin.2.1 3 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  have hsup : spinSector 3 1 ⊔ spinSector 3 3 = ⊤ := by
    rw [eq_top_iff, ← hfin.2.2.1]
    refine iSup₂_le fun j2 hj2 => ?_
    rcases hj2 with ⟨h1, h2⟩
    have hj : j2 = 1 ∨ j2 = 3 := by omega
    rcases hj with rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
  apply le_antisymm
  · intro x hx
    have hx_top : x ∈ spinSector 3 1 ⊔ spinSector 3 3 := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hx_top with ⟨u, hu, v, hv, rfl⟩
    have hv_orth : v ∈ (spinSector 3 1)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      exact (Submodule.isOrtho_iff_inner_eq.mp horth.symm) w hw v hv
    have hu_orth : u ∈ (spinSector 3 1)ᗮ := by
      have : u = (u + v) - v := by abel
      rw [this]
      exact (spinSector 3 1)ᗮ.sub_mem hx hv_orth
    have hu0 : u = 0 := by
      have hinner : inner ℂ u u = 0 := (Submodule.mem_orthogonal _ _).mp hu_orth u hu
      exact inner_self_eq_zero.mp hinner
    simpa [hu0] using hv
  · intro v hv
    rw [Submodule.mem_orthogonal]
    intro w hw
    exact (Submodule.isOrtho_iff_inner_eq.mp horth.symm) w hw v hv

private lemma real_smul_eq (r : ℝ) (M : Matrix (Qubits 3) (Qubits 3) ℂ) :
    r • M = (r : ℂ) • M := by
  ext x y; simp [Complex.real_smul]

private lemma mem_exchangeLie_of_pair (a b : Fin 3) (hab : a ≠ b) :
    Complex.I • exchange a b ∈ exchangeLie 3 :=
  LieSubalgebra.subset_lieSpan ⟨a, b, hab, rfl⟩

private lemma S3_div3_mem_lie :
    Complex.I • ((1 / 3 : ℂ) • S3) ∈ exchangeLie 3 := by
  have heq : Complex.I • ((1 / 3 : ℂ) • S3) =
      (1 / 3 : ℝ) • (Complex.I • E01 + Complex.I • E02 + Complex.I • E12) := by
    rw [real_smul_eq]
    ext x y
    simp only [S3, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    push_cast; ring
  rw [heq]
  exact (exchangeLie 3).smul_mem _ ((exchangeLie 3).add_mem
    ((exchangeLie 3).add_mem (mem_exchangeLie_of_pair 0 1 (by decide))
      (mem_exchangeLie_of_pair 0 2 (by decide)))
    (mem_exchangeLie_of_pair 1 2 (by decide)))

private lemma Z3_mem_sectorSet : Z3 ∈ sectorSet 3 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Z3ᴴ = Z3
    rw [Z3, neg_two_smul_E01, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
    have h13 : star (1 / 3 : ℂ) = 1 / 3 := by norm_num
    have h2 : star (-2 : ℂ) = -2 := by norm_num
    rw [h13, h2, E01, E02, E12, (exchange_isHermitian _ _).eq, (exchange_isHermitian _ _).eq,
      (exchange_isHermitian _ _).eq]
  · have heq : Complex.I • Z3 =
        (1 / 3 : ℝ) • ((-2 : ℝ) • (Complex.I • E01) + Complex.I • E02 + Complex.I • E12) := by
      rw [real_smul_eq, real_smul_eq]
      ext x y
      simp only [Z3, neg_two_smul_E01, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      push_cast; ring
    rw [heq]
    exact (exchangeLie 3).smul_mem _ ((exchangeLie 3).add_mem
      ((exchangeLie 3).add_mem ((exchangeLie 3).smul_mem _ (mem_exchangeLie_of_pair 0 1 (by decide)))
        (mem_exchangeLie_of_pair 0 2 (by decide)))
      (mem_exchangeLie_of_pair 1 2 (by decide)))
  · intro ψ hψ
    rw [orth_spinSector_3_1] at hψ
    obtain ⟨h1, h2, h3⟩ := exchanges_fix_spin3 ψ hψ
    simp only [Z3, neg_two_smul_E01, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      h1, h2, h3]
    module
  · rw [Z3, neg_two_smul_E01, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, E01, E02, E12, trace_exchange_three 0 1 (by decide),
      trace_exchange_three 0 2 (by decide), trace_exchange_three 1 2 (by decide)]
    norm_num

private lemma X3_mem_sectorSet : X3 ∈ sectorSet 3 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change X3ᴴ = X3
    rw [X3, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, E02, E12,
      (exchange_isHermitian _ _).eq, (exchange_isHermitian _ _).eq]
    congr 1
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
  · have heq : Complex.I • X3 =
        ((Real.sqrt 3)⁻¹ : ℝ) • (Complex.I • E02 - Complex.I • E12) := by
      rw [real_smul_eq]
      ext x y
      simp only [X3, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.ofReal_inv]
      ring
    rw [heq]
    exact (exchangeLie 3).smul_mem _ ((exchangeLie 3).sub_mem
      (mem_exchangeLie_of_pair 0 2 (by decide)) (mem_exchangeLie_of_pair 1 2 (by decide)))
  · intro ψ hψ
    rw [orth_spinSector_3_1] at hψ
    obtain ⟨_, h2, h3⟩ := exchanges_fix_spin3 ψ hψ
    simp only [X3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      h2, h3, sub_self, smul_zero]
  · rw [X3, Matrix.trace_smul, Matrix.trace_sub, E02, E12,
      trace_exchange_three 0 2 (by decide), trace_exchange_three 1 2 (by decide)]
    norm_num

private lemma Y3_mem_sectorSet : Y3 ∈ sectorSet 3 1 := by
  have hZ := Z3_mem_sectorSet
  have hX := X3_mem_sectorSet
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Y3ᴴ = Y3
    rw [Y3, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZ.1.eq, hX.1.eq]
    have h12 : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    rw [h12, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
  · have heq : Complex.I • Y3 = (1 / 2 : ℝ) • ⁅Complex.I • Z3, Complex.I • X3⁆ := by
      change Complex.I • ((1 / 2 : ℂ) • (Complex.I • (Z3 * X3 - X3 * Z3))) =
        (1 / 2 : ℝ) • ((Complex.I • Z3) * (Complex.I • X3) - (Complex.I • X3) * (Complex.I • Z3))
      rw [real_smul_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
      ext x y
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [heq]
    exact (exchangeLie 3).smul_mem _ ((exchangeLie 3).lie_mem hZ.2.1 hX.2.1)
  · intro ψ hψ
    simp only [Y3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hZ.2.2.1 ψ hψ, hX.2.2.1 ψ hψ, map_zero, sub_self, smul_zero]
  · rw [Y3, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm,
      sub_self, smul_zero, smul_zero]

private lemma sectorSet_add {n j2 : ℕ} {A B : Matrix (Qubits n) (Qubits n) ℂ}
    (hA : A ∈ sectorSet n j2) (hB : B ∈ sectorSet n j2) :
    A + B ∈ sectorSet n j2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (A + B)ᴴ = A + B
    rw [Matrix.conjTranspose_add, hA.1.eq, hB.1.eq]
  · rw [smul_add]; exact (exchangeLie n).add_mem hA.2.1 hB.2.1
  · intro ψ hψ
    rw [map_add, LinearMap.add_apply, hA.2.2.1 ψ hψ, hB.2.2.1 ψ hψ, add_zero]
  · rw [Matrix.trace_add, hA.2.2.2, hB.2.2.2, add_zero]

private lemma sectorSet_smul_real {n j2 : ℕ} (r : ℝ) {A : Matrix (Qubits n) (Qubits n) ℂ}
    (hA : A ∈ sectorSet n j2) :
    (r : ℂ) • A ∈ sectorSet n j2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1.eq]
  · have heq : Complex.I • ((r : ℂ) • A) = r • (Complex.I • A) := by
      ext x y; simp [Complex.real_smul]; ring
    rw [heq]; exact (exchangeLie n).smul_mem r hA.2.1
  · intro ψ hψ
    rw [map_smul, LinearMap.smul_apply, hA.2.2.1 ψ hψ, smul_zero]
  · rw [Matrix.trace_smul, hA.2.2.2, smul_zero]

private lemma sectorSet_zero (n j2 : ℕ) : (0 : Matrix (Qubits n) (Qubits n) ℂ) ∈ sectorSet n j2 := by
  refine ⟨by simp [Matrix.IsHermitian], by simp, by simp, by simp⟩

private lemma sz_ket_three (b : Qubits 3) :
    Matrix.toEuclideanLin ((1 / 2 : ℂ) • partialS 3 3 2) (ket b) =
      (((if b 0 then (-1 : ℂ) else 1) + (if b 1 then (-1 : ℂ) else 1) +
        (if b 2 then (-1 : ℂ) else 1)) / 2) • ket b := by
  have hon : ∀ j : Fin 3, Matrix.toEuclideanLin (onWire j (pauli 2)) (ket b) =
      (if b j then (-1 : ℂ) else 1) • ket b := by
    intro j
    ext x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ket,
      PiLp.single_apply, onWire, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · by_cases hxb : x = b
      · subst hxb
        have hpauli : pauli 2 (x j) (x j) = if x j then (-1 : ℂ) else 1 := by
          cases x j <;> simp [pauli, pauliZ]
        simp [hpauli]
      · rw [if_neg hxb, mul_zero, if_pos rfl, mul_one]
        by_cases hall : ∀ k : Fin 3, k ≠ j → x k = b k
        · rw [if_pos hall]
          have hneq : x j ≠ b j := by
            intro heq; apply hxb; ext k; by_cases hkj : k = j
            · subst hkj; exact heq
            · exact hall k hkj
          cases h1 : x j <;> cases h2 : b j <;> simp_all [pauli, pauliZ]
        · rw [if_neg hall]
    · intro y _ hyb; simp [hyb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hS : partialS 3 3 2 =
      onWire (0 : Fin 3) (pauli 2) + onWire (1 : Fin 3) (pauli 2) + onWire (2 : Fin 3) (pauli 2) := by
    have hfilt : Finset.univ.filter (fun i : Fin 3 => (i : ℕ) < 3) = {(0 : Fin 3), 1, 2} := by
      decide
    rw [partialS, hfilt]
    simp [add_assoc]
  rw [map_smul, LinearMap.smul_apply, hS, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply,
    hon 0, hon 1, hon 2, ← add_smul, ← add_smul, smul_smul]
  congr 1; ring

private lemma basis_pair_three (m2 : ℤ) (hm : LegalM 1 m2) :
    ∃ u ∈ dfs 3 1 m2, ∃ v ∈ dfs 3 1 m2, Orthonormal ℂ ![u, v] ∧
      Matrix.toEuclideanLin Z3 u = u ∧
      Matrix.toEuclideanLin Z3 v = -v ∧
      Matrix.toEuclideanLin X3 u = v ∧
      Matrix.toEuclideanLin X3 v = u := by
  have hm_cases : m2 = 1 ∨ m2 = -1 := by
    rcases hm with ⟨h1, ⟨k, hk⟩⟩
    have hle : -1 ≤ m2 ∧ m2 ≤ 1 := abs_le.mp h1
    omega
  let s : Bool := decide (m2 = -1)
  let b0 : Qubits 3 := ![!s, s, s]
  let b1 : Qubits 3 := ![s, !s, s]
  let b2 : Qubits 3 := ![s, s, !s]
  have hb01 : b0 ≠ b1 := by intro h; have := congrFun h 0; cases s <;> simp [b0, b1] at this
  have hb02 : b0 ≠ b2 := by intro h; have := congrFun h 0; cases s <;> simp [b0, b2] at this
  have hb12 : b1 ≠ b2 := by intro h; have := congrFun h 1; cases s <;> simp [b1, b2] at this
  have hs01_0 : b0 ∘ Equiv.swap (0 : Fin 3) 1 = b1 := by ext i; fin_cases i <;> simp [b0, b1, Equiv.swap_apply_def]
  have hs01_1 : b1 ∘ Equiv.swap (0 : Fin 3) 1 = b0 := by ext i; fin_cases i <;> simp [b0, b1, Equiv.swap_apply_def]
  have hs01_2 : b2 ∘ Equiv.swap (0 : Fin 3) 1 = b2 := by ext i; fin_cases i <;> simp [b2, Equiv.swap_apply_def]
  have hs02_0 : b0 ∘ Equiv.swap (0 : Fin 3) 2 = b2 := by ext i; fin_cases i <;> simp [b0, b2, Equiv.swap_apply_def]
  have hs02_1 : b1 ∘ Equiv.swap (0 : Fin 3) 2 = b1 := by ext i; fin_cases i <;> simp [b1, Equiv.swap_apply_def]
  have hs02_2 : b2 ∘ Equiv.swap (0 : Fin 3) 2 = b0 := by ext i; fin_cases i <;> simp [b0, b2, Equiv.swap_apply_def]
  have hs12_0 : b0 ∘ Equiv.swap (1 : Fin 3) 2 = b0 := by ext i; fin_cases i <;> simp [b0, Equiv.swap_apply_def]
  have hs12_1 : b1 ∘ Equiv.swap (1 : Fin 3) 2 = b2 := by ext i; fin_cases i <;> simp [b1, b2, Equiv.swap_apply_def]
  have hs12_2 : b2 ∘ Equiv.swap (1 : Fin 3) 2 = b1 := by ext i; fin_cases i <;> simp [b1, b2, Equiv.swap_apply_def]
  have hsz_b : ∀ b ∈ ({b0, b1, b2} : Set (Qubits 3)), ket b ∈ szEigenspace 3 m2 := by
    intro b hb
    simp only [szEigenspace, LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero]
    rw [sz_ket_three, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply]
    congr 1
    rcases hm_cases with rfl | rfl <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb <;>
      rcases hb with rfl | rfl | rfl <;> simp [s, b0, b1, b2] <;> norm_num
  let u : EuclideanSpace ℂ (Qubits 3) := ((Real.sqrt 2 : ℂ)⁻¹) • (ket b0 - ket b1)
  let v : EuclideanSpace ℂ (Qubits 3) :=
    ((Real.sqrt 6 : ℂ)⁻¹) • ((2 : ℂ) • ket b2 - ket b0 - ket b1)
  have hE01_u : Matrix.toEuclideanLin E01 u = -u := by
    simp only [u, E01, map_smul, map_sub, exchange_ket, hs01_0, hs01_1]
    module
  have hE02_u : Matrix.toEuclideanLin E02 u = ((Real.sqrt 2 : ℂ)⁻¹) • (ket b2 - ket b1) := by
    simp only [u, E02, map_smul, map_sub, exchange_ket, hs02_0, hs02_1]
  have hE12_u : Matrix.toEuclideanLin E12 u = ((Real.sqrt 2 : ℂ)⁻¹) • (ket b0 - ket b2) := by
    simp only [u, E12, map_smul, map_sub, exchange_ket, hs12_0, hs12_1]
  have hS3_u : Matrix.toEuclideanLin S3 u = 0 := by
    simp only [S3, map_add, LinearMap.add_apply, hE01_u, hE02_u, hE12_u, u]
    module
  have hE01_v : Matrix.toEuclideanLin E01 v = v := by
    simp only [v, E01, map_smul, map_sub, exchange_ket, hs01_0, hs01_1, hs01_2]
    module
  have hE02_v : Matrix.toEuclideanLin E02 v =
      ((Real.sqrt 6 : ℂ)⁻¹) • ((2 : ℂ) • ket b0 - ket b2 - ket b1) := by
    simp only [v, E02, map_smul, map_sub, exchange_ket, hs02_0, hs02_1, hs02_2]
  have hE12_v : Matrix.toEuclideanLin E12 v =
      ((Real.sqrt 6 : ℂ)⁻¹) • ((2 : ℂ) • ket b1 - ket b0 - ket b2) := by
    simp only [v, E12, map_smul, map_sub, exchange_ket, hs12_0, hs12_1, hs12_2]
  have hS3_v : Matrix.toEuclideanLin S3 v = 0 := by
    simp only [S3, map_add, LinearMap.add_apply, hE01_v, hE02_v, hE12_v, v]
    module
  have hu_mem : u ∈ dfs 3 1 m2 := by
    refine ⟨(mem_spinSector_3_1_iff u).mpr hS3_u, ?_⟩
    exact (szEigenspace 3 m2).smul_mem _ ((szEigenspace 3 m2).sub_mem
      (hsz_b b0 (by simp)) (hsz_b b1 (by simp)))
  have hv_mem : v ∈ dfs 3 1 m2 := by
    refine ⟨(mem_spinSector_3_1_iff v).mpr hS3_v, ?_⟩
    exact (szEigenspace 3 m2).smul_mem _ ((szEigenspace 3 m2).sub_mem
      ((szEigenspace 3 m2).sub_mem ((szEigenspace 3 m2).smul_mem _ (hsz_b b2 (by simp)))
        (hsz_b b0 (by simp)))
      (hsz_b b1 (by simp)))
  have hket_inner : ∀ x y : Qubits 3, inner ℂ (ket x) (ket y) = if x = y then 1 else 0 := by
    intro x y
    by_cases h : x = y
    · subst h; simp [ket]
    · simp [ket, EuclideanSpace.inner_single_left, h]
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hsqrt3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hsqrt6 : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hsqrt32 : (Real.sqrt 3 : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt 6 : ℂ) := by
    norm_cast; rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hu_norm : inner ℂ u u = 1 := by
    simp only [u, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hket_inner, hb01, hb01.symm, if_true, if_false, sub_zero, zero_sub]
    have hconj : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    rw [hconj]
    calc
      (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * 1 - (Real.sqrt 2 : ℂ)⁻¹ * -1)
          = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ * 2 := by ring
      _ = 1 := by rw [hsqrt2]; norm_num
  have hv_norm : inner ℂ v v = 1 := by
    simp only [v, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hket_inner, hb01, hb01.symm, hb02, hb02.symm, hb12, hb12.symm, if_true, if_false]
    have hconj : (starRingEnd ℂ) ((Real.sqrt 6 : ℂ)⁻¹) = (Real.sqrt 6 : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by rw [map_ofNat]
    rw [hconj, h2]
    calc
      (Real.sqrt 6 : ℂ)⁻¹ *
          (2 * ((Real.sqrt 6 : ℂ)⁻¹ * (2 * 1 - 0 - 0)) -
            (Real.sqrt 6 : ℂ)⁻¹ * (2 * 0 - 1 - 0) -
            (Real.sqrt 6 : ℂ)⁻¹ * (2 * 0 - 0 - 1))
          = ((Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ))⁻¹ * 6 := by ring
      _ = 1 := by rw [hsqrt6]; norm_num
  have huv_orth : inner ℂ u v = 0 := by
    simp only [u, v, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hket_inner, hb01, hb01.symm, hb02, hb12, if_true, if_false]
    ring
  have hon : Orthonormal ℂ ![u, v] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa using hu_norm
    · simpa using huv_orth
    · have : inner ℂ v u = 0 := by rw [← inner_conj_symm, huv_orth, map_zero]
      simpa using this
    · simpa using hv_norm
  have hZ_apply : ∀ w : EuclideanSpace ℂ (Qubits 3),
      Matrix.toEuclideanLin Z3 w =
        (1 / 3 : ℂ) • ((-2 : ℂ) • Matrix.toEuclideanLin E01 w +
          Matrix.toEuclideanLin E02 w + Matrix.toEuclideanLin E12 w) := by
    intro w
    rw [Z3, neg_two_smul_E01, map_smul, map_add, map_add, map_smul]
    rfl
  have hZ_u : Matrix.toEuclideanLin Z3 u = u := by
    rw [hZ_apply, hE01_u, hE02_u, hE12_u]
    dsimp only [u]
    module
  have hZ_v : Matrix.toEuclideanLin Z3 v = -v := by
    rw [hZ_apply, hE01_v, hE02_v, hE12_v]
    dsimp only [v]
    module
  have hX_u : Matrix.toEuclideanLin X3 u = v := by
    simp only [X3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hE02_u, hE12_u, v]
    rw [← smul_sub, smul_smul, ← mul_inv, hsqrt32]
    congr 1
    module
  have hX_v : Matrix.toEuclideanLin X3 v = u := by
    simp only [X3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hE02_v, hE12_v, u]
    rw [← smul_sub, smul_smul]
    have hcoef : ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 6 : ℂ)⁻¹) * (3 : ℂ) = (Real.sqrt 2 : ℂ)⁻¹ := by
      have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
        exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
      have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
      rw [← hsqrt32, ← hsqrt3]
      field_simp [hs3_ne, hs2_ne]
    have hvec : ((2 : ℂ) • ket b0 - ket b2 - ket b1) - ((2 : ℂ) • ket b1 - ket b0 - ket b2) =
        (3 : ℂ) • (ket b0 - ket b1) := by module
    rw [hvec, smul_smul, hcoef]
  exact ⟨u, hu_mem, v, hv_mem, hon, hZ_u, hZ_v, hX_u, hX_v⟩

private lemma trace_eq_sum_of_isSuOn {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (v : κ → EuclideanSpace ℂ ι)
    (hon : Orthonormal ℂ v) (hspan : Submodule.span ℂ (Set.range v) = U)
    (A : Matrix ι ι ℂ) (hA : IsSuOn U A) :
    A.trace = ∑ k : κ, inner ℂ (v k) (Matrix.toEuclideanLin A (v k)) := by
  let B : Matrix ι ι ℂ := ∑ k : κ, Matrix.of fun x y =>
    Matrix.toEuclideanLin A (v k) x * star (v k y)
  have hB_apply : ∀ ψ : EuclideanSpace ℂ ι,
      Matrix.toEuclideanLin B ψ = ∑ k : κ, inner ℂ (v k) ψ • Matrix.toEuclideanLin A (v k) := by
    intro ψ
    ext x
    have hrhs : (∑ k : κ, inner ℂ (v k) ψ • Matrix.toEuclideanLin A (v k)).ofLp x =
        ∑ k : κ, inner ℂ (v k) ψ * (Matrix.toEuclideanLin A (v k)).ofLp x := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rw [hrhs]
    simp only [B, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Complex.star_def,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => by
      change A x z * (v k).ofLp z * (starRingEnd ℂ) ((v k).ofLp y) * ψ.ofLp y =
        ψ.ofLp y * (starRingEnd ℂ) ((v k).ofLp y) * (A x z * (v k).ofLp z)
      ring
  have hBA_eq : Matrix.toEuclideanLin B = Matrix.toEuclideanLin A := by
    ext ψ
    have hdecomp : ψ ∈ U ⊔ Uᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rcases Submodule.mem_sup.mp hdecomp with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, map_add]
    have hw0 : Matrix.toEuclideanLin B w = Matrix.toEuclideanLin A w := by
      rw [hA.2.2.1 w hw, hB_apply w]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hvk : v k ∈ U := by rw [← hspan]; exact Submodule.subset_span ⟨k, rfl⟩
      rw [(Submodule.mem_orthogonal U w).mp hw (v k) hvk, zero_smul]
    have hu0 : Matrix.toEuclideanLin B u = Matrix.toEuclideanLin A u := by
      rw [← hspan] at hu
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
        (fun c x _ hx => by simp [hx]) hu
      rintro _ ⟨j, rfl⟩
      rw [hB_apply (v j)]
      rw [Finset.sum_eq_single j]
      · have hjj : inner ℂ (v j) (v j) = 1 := by simpa using (orthonormal_iff_ite.mp hon) j j
        rw [hjj, one_smul]
      · intro k _ hkj
        have hkj0 : inner ℂ (v k) (v j) = 0 := by simpa [hkj] using (orthonormal_iff_ite.mp hon) k j
        rw [hkj0, zero_smul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hu0, hw0]
  have hBA : B = A := Matrix.toEuclideanLin.injective hBA_eq
  calc
    A.trace = B.trace := congrArg Matrix.trace hBA.symm
    _ = ∑ k : κ, (Matrix.of fun x y => Matrix.toEuclideanLin A (v k) x * star (v k y)).trace := by
        simp [B, Matrix.trace_sum]
    _ = ∑ k : κ, inner ℂ (v k) (Matrix.toEuclideanLin A (v k)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [mul_comm]

private lemma isSuOn_eq_zero_of_finrank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℂ (EuclideanSpace ℂ ι)) (hdim : Module.finrank ℂ U = 1)
    (A : Matrix ι ι ℂ) (hA : IsSuOn U A) :
    ∀ ψ ∈ U, Matrix.toEuclideanLin A ψ = 0 := by
  let b := stdOrthonormalBasis ℂ U
  let i0 : Fin (Module.finrank ℂ U) := ⟨0, by omega⟩
  let v : Fin 1 → EuclideanSpace ℂ ι := fun _ => (b i0 : EuclideanSpace ℂ ι)
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    change inner ℂ (b i0 : EuclideanSpace ℂ ι) (b i0 : EuclideanSpace ℂ ι) = 1
    have h0 := (orthonormal_iff_ite.mp b.orthonormal) i0 i0
    rw [if_pos rfl] at h0
    exact h0
  have hspan : Submodule.span ℂ (Set.range v) = U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨_, rfl⟩
      exact (b i0).2
    · rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, hdim]
  have htr := trace_eq_sum_of_isSuOn U v hon hspan A hA
  rw [hA.2.2.2, Fin.sum_univ_one] at htr
  have hv_mem : v 0 ∈ U := (b i0).2
  have hAv_mem : Matrix.toEuclideanLin A (v 0) ∈ U := hA.2.1 _ hv_mem
  have hAv_eq : Matrix.toEuclideanLin A (v 0) = inner ℂ (v 0) (Matrix.toEuclideanLin A (v 0)) • v 0 := by
    rw [← hspan] at hAv_mem
    have hrange : Set.range v = {v 0} := by ext x; simp [Fin.exists_fin_one, eq_comm]
    rw [hrange, Submodule.mem_span_singleton] at hAv_mem
    rcases hAv_mem with ⟨c, hc⟩
    have hv00 : inner ℂ (v 0) (v 0) = 1 := by simpa using (orthonormal_iff_ite.mp hon) 0 0
    rw [← hc, inner_smul_right, hv00, mul_one]
  have hAv0 : Matrix.toEuclideanLin A (v 0) = 0 := by
    rw [hAv_eq, ← htr, zero_smul]
  intro ψ hψ
  rw [← hspan] at hψ
  have hrange : Set.range v = {v 0} := by ext x; simp [Fin.exists_fin_one, eq_comm]
  rw [hrange, Submodule.mem_span_singleton] at hψ
  rcases hψ with ⟨c, rfl⟩
  rw [map_smul, hAv0, smul_zero]

private lemma sectorUniversal_three : SectorUniversal 3 := by
  have hfin := CollectiveDFS.dfs_finrank 3
  intro j2 hj2 m2 hm2
  have hj_cases : j2 = 1 ∨ j2 = 3 := by rcases hj2 with ⟨h1, h2⟩; omega
  rcases hj_cases with rfl | rfl
  · obtain ⟨u, hu, v, hv, hon, hZu, hZv, hXu, hXv⟩ := basis_pair_three m2 hm2
    have hdim : Module.finrank ℂ (dfs 3 1 m2) = 2 := by
      have h := hfin.1 1 ⟨by omega, by omega⟩ m2 hm2
      norm_num [Nat.factorial] at h
      omega
    have hspan : Submodule.span ℂ (Set.range ![u, v]) = dfs 3 1 m2 := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact hu
        · exact hv
      · rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, hdim]
    have hYu : Matrix.toEuclideanLin Y3 u = (-Complex.I) • v := by
      simp only [Y3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        toEuclideanLin_mul_apply, hXu, hZu, hZv]
      module
    have hYv : Matrix.toEuclideanLin Y3 v = Complex.I • u := by
      simp only [Y3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        toEuclideanLin_mul_apply, hZu, hZv, hXv, map_neg]
      module
    intro A hA
    have htr := trace_eq_sum_of_isSuOn (dfs 3 1 m2) ![u, v] hon hspan A hA
    rw [hA.2.2.2, Fin.sum_univ_two] at htr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htr
    have hAu_re : inner ℂ u (Matrix.toEuclideanLin A u) =
        ((inner ℂ u (Matrix.toEuclideanLin A u)).re : ℂ) := by
      have hsymm : inner ℂ u (Matrix.toEuclideanLin A u) =
          starRingEnd ℂ (inner ℂ u (Matrix.toEuclideanLin A u)) := by
        rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.1.eq]
      apply Complex.ext
      · simp
      · have := congrArg Complex.im hsymm
        simp only [Complex.conj_im] at this
        simp only [Complex.ofReal_im]
        linarith
    have hAv_eq : inner ℂ v (Matrix.toEuclideanLin A v) =
        -((inner ℂ u (Matrix.toEuclideanLin A u)).re : ℂ) := by
      rw [← hAu_re]
      exact eq_neg_of_add_eq_zero_right htr.symm
    have hAuv : inner ℂ u (Matrix.toEuclideanLin A v) =
        starRingEnd ℂ (inner ℂ v (Matrix.toEuclideanLin A u)) := by
      rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.1.eq]
    let a : ℝ := (inner ℂ u (Matrix.toEuclideanLin A u)).re
    let b : ℝ := (inner ℂ v (Matrix.toEuclideanLin A u)).re
    let c : ℝ := (inner ℂ v (Matrix.toEuclideanLin A u)).im
    let X : Matrix (Qubits 3) (Qubits 3) ℂ :=
      (a : ℂ) • Z3 + (b : ℂ) • X3 + ((-c : ℝ) : ℂ) • Y3
    have hX_mem : X ∈ sectorSet 3 1 :=
      sectorSet_add (sectorSet_add (sectorSet_smul_real a Z3_mem_sectorSet)
        (sectorSet_smul_real b X3_mem_sectorSet))
        (sectorSet_smul_real (-c) Y3_mem_sectorSet)
    have hdecomp_vec : ∀ ψ ∈ dfs 3 1 m2, ψ = inner ℂ u ψ • u + inner ℂ v ψ • v := by
      intro ψ hψ
      rw [← hspan] at hψ
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
        rw [inner_add_right, inner_add_right, add_smul, add_smul]
        calc x + y = (inner ℂ u x • u + inner ℂ v x • v) + (inner ℂ u y • u + inner ℂ v y • v) := by
              rw [← hx, ← hy]
          _ = (inner ℂ u x • u + inner ℂ u y • u) + (inner ℂ v x • v + inner ℂ v y • v) := by abel)
        (fun r x _ hx => by
          rw [inner_smul_right, inner_smul_right]
          calc r • x = r • (inner ℂ u x • u + inner ℂ v x • v) := by rw [← hx]
            _ = (r * inner ℂ u x) • u + (r * inner ℂ v x) • v := by module) hψ
      rintro _ ⟨i, rfl⟩
      have hun : ‖u‖ = 1 := by simpa using hon.1 0
      have huv : inner ℂ u v = 0 := by simpa using (orthonormal_iff_ite.mp hon) 0 1
      have hvu : inner ℂ v u = 0 := by simpa using (orthonormal_iff_ite.mp hon) 1 0
      have hvn : ‖v‖ = 1 := by simpa using hon.1 1
      fin_cases i
      · simp [hun, hvu]
      · simp [hvn, huv]
    have hXu_eq : Matrix.toEuclideanLin X u = Matrix.toEuclideanLin A u := by
      rw [hdecomp_vec _ (hA.2.1 u hu)]
      simp only [X, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hZu, hXu, hYu, smul_smul]
      have h1 : (a : ℂ) = inner ℂ u (Matrix.toEuclideanLin A u) := hAu_re.symm
      have h2 : (b : ℂ) + (-c : ℂ) * -Complex.I = inner ℂ v (Matrix.toEuclideanLin A u) := by
        apply Complex.ext <;> simp [b, c]
      rw [← h1, ← h2]
      module
    have hXv_eq : Matrix.toEuclideanLin X v = Matrix.toEuclideanLin A v := by
      rw [hdecomp_vec _ (hA.2.1 v hv)]
      simp only [X, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        hZv, hXv, hYv, smul_smul]
      have h1 : (-a : ℂ) = inner ℂ v (Matrix.toEuclideanLin A v) := by
        simpa [a] using hAv_eq.symm
      have h2 : (b : ℂ) + (-c : ℂ) * Complex.I = inner ℂ u (Matrix.toEuclideanLin A v) := by
        rw [hAuv, Complex.ext_iff]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
        constructor <;> simp [b, c]
      rw [← h1, ← h2]
      module
    refine ⟨X, hX_mem, fun ψ hψ => ?_⟩
    rw [hdecomp_vec ψ hψ]
    simp only [LinearMap.map_add, LinearMap.map_smul, hXu_eq, hXv_eq]
  · have hdim : Module.finrank ℂ (dfs 3 3 m2) = 1 := by
      have h := hfin.1 3 ⟨by omega, by omega⟩ m2 hm2
      norm_num [Nat.factorial] at h
      omega
    intro A hA
    refine ⟨0, sectorSet_zero 3 3, fun ψ hψ => ?_⟩
    rw [isSuOn_eq_zero_of_finrank_eq_one (dfs 3 3 m2) hdim A hA ψ hψ, map_zero, LinearMap.zero_apply]

end BaseThreeAux

theorem solution :
    SectorUniversal 3 ∧
    Complex.I • ((1 / 3 : ℂ) • (exchange (0 : Fin 3) 1 + exchange 0 2 + exchange 1 2)) ∈
      exchangeLie 3 ∧
    (∀ ψ ∈ spinSector 3 3, Matrix.toEuclideanLin
      ((1 / 3 : ℂ) • (exchange (0 : Fin 3) 1 + exchange 0 2 + exchange 1 2)) ψ = ψ) ∧
    (∀ ψ ∈ spinSector 3 1, Matrix.toEuclideanLin
      ((1 / 3 : ℂ) • (exchange (0 : Fin 3) 1 + exchange 0 2 + exchange 1 2)) ψ = 0) ∧
    (1 / 3 : ℂ) • (-2 • exchange (0 : Fin 3) 1 + exchange 0 2 + exchange 1 2) ∈ sectorSet 3 1 ∧
    ((Real.sqrt 3 : ℂ))⁻¹ • (exchange (0 : Fin 3) 2 - exchange 1 2) ∈ sectorSet 3 1 ∧
    (∀ m2 : ℤ, LegalM 1 m2 → ∃ u ∈ dfs 3 1 m2, ∃ v ∈ dfs 3 1 m2, Orthonormal ℂ ![u, v] ∧
      Matrix.toEuclideanLin
        ((1 / 3 : ℂ) • (-2 • exchange (0 : Fin 3) 1 + exchange 0 2 + exchange 1 2)) u = u ∧
      Matrix.toEuclideanLin
        ((1 / 3 : ℂ) • (-2 • exchange (0 : Fin 3) 1 + exchange 0 2 + exchange 1 2)) v = -v ∧
      Matrix.toEuclideanLin ((Real.sqrt 3 : ℂ)⁻¹ • (exchange (0 : Fin 3) 2 - exchange 1 2)) u = v ∧
      Matrix.toEuclideanLin ((Real.sqrt 3 : ℂ)⁻¹ • (exchange (0 : Fin 3) 2 - exchange 1 2)) v =
        u) := by
  refine ⟨BaseThreeAux.sectorUniversal_three, BaseThreeAux.S3_div3_mem_lie, ?_, ?_,
    BaseThreeAux.Z3_mem_sectorSet, BaseThreeAux.X3_mem_sectorSet, BaseThreeAux.basis_pair_three⟩
  · intro ψ hψ
    have h := (BaseThreeAux.mem_spinSector_3_3_iff ψ).mp hψ
    change Matrix.toEuclideanLin ((1 / 3 : ℂ) • BaseThreeAux.S3) ψ = ψ
    rw [map_smul, LinearMap.smul_apply, h, smul_smul]
    norm_num
  · intro ψ hψ
    have h := (BaseThreeAux.mem_spinSector_3_1_iff ψ).mp hψ
    change Matrix.toEuclideanLin ((1 / 3 : ℂ) • BaseThreeAux.S3) ψ = 0
    rw [map_smul, LinearMap.smul_apply, h, smul_zero]
