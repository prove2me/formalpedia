-- Prove2me | solution 1 for CollectiveDFS.base_four
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T00:58:15.35682+00:00
-- url     : https://prove2.me/submissions/b71de995-bd93-40a4-9a1f-7af0cbccf5d1

import Mathlib
import Definitions.hex_68.hex_6d.Def_CollectiveDFS_SectorUniversal
import Theorems.hex_4b.hex_82.Thm_CollectiveDFS_casimir_eq_exchange
import Theorems.hex_ca.hex_08.Thm_CollectiveDFS_dfs_finrank
import Theorems.hex_9b.hex_29.Thm_CollectiveDFS_exchange_commute_collective

attribute [local instance 100] LieRing.ofAssociativeRing

open QAlgorithms CollectiveDFS
open scoped Matrix

namespace BaseFourAux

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
      ← toEuclideanLin_mul_apply, (exchange_isHermitian a b).eq,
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
  · by_cases h : y = x ∘ Equiv.swap a b <;> simp [h]
  · intro z _ hz; simp [hz]
  · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma trace_exchange_four (a b : Fin 4) (hab : a ≠ b) :
    (exchange a b).trace = 8 := by
  have hcard : ∀ u v : Fin 4, u ≠ v →
      (Finset.univ.filter (fun x : Qubits 4 => x = x ∘ Equiv.swap u v)).card = 8 := by
    decide
  have h : (exchange a b).trace = ∑ x : Qubits 4, if x = x ∘ Equiv.swap a b then (1 : ℂ) else 0 := by
    simp [Matrix.trace, Matrix.diag, exchange]
  rw [h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard a b hab

private def E01 : Matrix (Qubits 4) (Qubits 4) ℂ := exchange (0 : Fin 4) 1
private def E02 : Matrix (Qubits 4) (Qubits 4) ℂ := exchange (0 : Fin 4) 2
private def E03 : Matrix (Qubits 4) (Qubits 4) ℂ := exchange (0 : Fin 4) 3
private def E12 : Matrix (Qubits 4) (Qubits 4) ℂ := exchange (1 : Fin 4) 2
private def E13 : Matrix (Qubits 4) (Qubits 4) ℂ := exchange (1 : Fin 4) 3
private def E23 : Matrix (Qubits 4) (Qubits 4) ℂ := exchange (2 : Fin 4) 3

private def C4 : Matrix (Qubits 4) (Qubits 4) ℂ := E01 + E02 + E03 + E12 + E13 + E23
private def A1 : Matrix (Qubits 4) (Qubits 4) ℂ := E01 - E23
private def A2 : Matrix (Qubits 4) (Qubits 4) ℂ := E02 - E13
private def A3 : Matrix (Qubits 4) (Qubits 4) ℂ := E03 - E12
private def B1 : Matrix (Qubits 4) (Qubits 4) ℂ := E01 + E23
private def B2 : Matrix (Qubits 4) (Qubits 4) ℂ := E02 + E13

private noncomputable def hComm (H K : Matrix (Qubits 4) (Qubits 4) ℂ) :
    Matrix (Qubits 4) (Qubits 4) ℂ :=
  Complex.I • (H * K - K * H)

private lemma casimir_four : partialCasimir 4 4 = C4 := by
  have hc := CollectiveDFS.casimir_eq_exchange 4 4 (by omega) (by omega)
  have hsum : ∑ q ∈ Finset.univ.filter
      (fun q : Fin 4 × Fin 4 => (q.1 : ℕ) < 4 ∧ (q.2 : ℕ) < 4 ∧ q.1 ≠ q.2),
      exchange q.1 q.2 = (2 : ℂ) • C4 := by
    have hfilt : Finset.univ.filter
        (fun q : Fin 4 × Fin 4 => (q.1 : ℕ) < 4 ∧ (q.2 : ℕ) < 4 ∧ q.1 ≠ q.2) =
        {((0 : Fin 4), (1 : Fin 4)), ((1 : Fin 4), (0 : Fin 4)),
         ((0 : Fin 4), (2 : Fin 4)), ((2 : Fin 4), (0 : Fin 4)),
         ((0 : Fin 4), (3 : Fin 4)), ((3 : Fin 4), (0 : Fin 4)),
         ((1 : Fin 4), (2 : Fin 4)), ((2 : Fin 4), (1 : Fin 4)),
         ((1 : Fin 4), (3 : Fin 4)), ((3 : Fin 4), (1 : Fin 4)),
         ((2 : Fin 4), (3 : Fin 4)), ((3 : Fin 4), (2 : Fin 4))} := by
      decide
    rw [hfilt]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Fin.reduceEq, and_self, or_self, not_false_eq_true, Finset.sum_singleton, and_false,
      false_and]
    rw [exchange_comm_wires (1 : Fin 4) 0, exchange_comm_wires (2 : Fin 4) 0,
      exchange_comm_wires (3 : Fin 4) 0, exchange_comm_wires (2 : Fin 4) 1,
      exchange_comm_wires (3 : Fin 4) 1, exchange_comm_wires (3 : Fin 4) 2]
    simp only [C4, E01, E02, E03, E12, E13, E23]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hc, hsum, smul_smul]
  have h1 : ((4 : ℕ) : ℂ) * (1 - ((4 : ℕ) : ℂ) / 4) = 0 := by norm_num
  have h2 : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  rw [h1, zero_smul, zero_add, h2, one_smul]

private lemma mem_spinSector_4_iff (j2 : ℕ) (ψ : EuclideanSpace ℂ (Qubits 4)) :
    ψ ∈ spinSector 4 j2 ↔
      Matrix.toEuclideanLin C4 ψ = (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • ψ := by
  simp only [spinSector, casimirEigenspace, LinearMap.mem_ker, casimir_four, map_sub,
    LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero]

private lemma exchanges_fix_spin4 (ψ : EuclideanSpace ℂ (Qubits 4)) (hψ : ψ ∈ spinSector 4 4) :
    Matrix.toEuclideanLin E01 ψ = ψ ∧
    Matrix.toEuclideanLin E02 ψ = ψ ∧
    Matrix.toEuclideanLin E03 ψ = ψ ∧
    Matrix.toEuclideanLin E12 ψ = ψ ∧
    Matrix.toEuclideanLin E13 ψ = ψ ∧
    Matrix.toEuclideanLin E23 ψ = ψ := by
  have hC4 : Matrix.toEuclideanLin C4 ψ = (6 : ℂ) • ψ := by
    have h := (mem_spinSector_4_iff 4 ψ).mp hψ
    have h6 : (((4 : ℕ) : ℂ) / 2) * (((4 : ℕ) : ℂ) / 2 + 1) = 6 := by norm_num
    rwa [h6] at h
  have hdiff_sq : ∀ (a b : Fin 4),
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
      ‖ψ - Matrix.toEuclideanLin E03 ψ‖ ^ 2 +
      ‖ψ - Matrix.toEuclideanLin E12 ψ‖ ^ 2 +
      ‖ψ - Matrix.toEuclideanLin E13 ψ‖ ^ 2 +
      ‖ψ - Matrix.toEuclideanLin E23 ψ‖ ^ 2 = 0 := by
    rw [E01, E02, E03, E12, E13, E23,
      hdiff_sq 0 1, hdiff_sq 0 2, hdiff_sq 0 3, hdiff_sq 1 2, hdiff_sq 1 3, hdiff_sq 2 3]
    have hre : (inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 4) 1) ψ)).re +
        (inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 4) 2) ψ)).re +
        (inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 4) 3) ψ)).re +
        (inner ℂ ψ (Matrix.toEuclideanLin (exchange (1 : Fin 4) 2) ψ)).re +
        (inner ℂ ψ (Matrix.toEuclideanLin (exchange (1 : Fin 4) 3) ψ)).re +
        (inner ℂ ψ (Matrix.toEuclideanLin (exchange (2 : Fin 4) 3) ψ)).re = 6 * ‖ψ‖ ^ 2 := by
      have hlin : inner ℂ ψ (Matrix.toEuclideanLin C4 ψ) = (6 : ℂ) * inner ℂ ψ ψ := by
        rw [hC4, inner_smul_right]
      have hsplit : inner ℂ ψ (Matrix.toEuclideanLin C4 ψ) =
          inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 4) 1) ψ) +
          inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 4) 2) ψ) +
          inner ℂ ψ (Matrix.toEuclideanLin (exchange (0 : Fin 4) 3) ψ) +
          inner ℂ ψ (Matrix.toEuclideanLin (exchange (1 : Fin 4) 2) ψ) +
          inner ℂ ψ (Matrix.toEuclideanLin (exchange (1 : Fin 4) 3) ψ) +
          inner ℂ ψ (Matrix.toEuclideanLin (exchange (2 : Fin 4) 3) ψ) := by
        simp [C4, E01, E02, E03, E12, E13, E23, map_add]
      rw [hsplit, inner_self_eq_norm_sq_to_K] at hlin
      have hre' := congrArg Complex.re hlin
      have h6r : ((6 : ℂ) * ((‖ψ‖ : ℂ) ^ 2)).re = 6 * ‖ψ‖ ^ 2 := by
        have : (6 : ℂ) * ((‖ψ‖ : ℂ) ^ 2) = (((6 * ‖ψ‖ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      simpa [h6r] using hre'
    linarith
  have hn1 := sq_nonneg ‖ψ - Matrix.toEuclideanLin E01 ψ‖
  have hn2 := sq_nonneg ‖ψ - Matrix.toEuclideanLin E02 ψ‖
  have hn3 := sq_nonneg ‖ψ - Matrix.toEuclideanLin E03 ψ‖
  have hn4 := sq_nonneg ‖ψ - Matrix.toEuclideanLin E12 ψ‖
  have hn5 := sq_nonneg ‖ψ - Matrix.toEuclideanLin E13 ψ‖
  have hn6 := sq_nonneg ‖ψ - Matrix.toEuclideanLin E23 ψ‖
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))).symm

private lemma orth_eq_of_isOrtho_sup_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Submodule ℂ (EuclideanSpace ℂ ι)) (horth : U ⟂ V) (hsup : U ⊔ V = ⊤) :
    Uᗮ = V := by
  apply le_antisymm
  · intro x hx
    have hx_top : x ∈ U ⊔ V := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hx_top with ⟨u, hu, v, hv, rfl⟩
    have hv_orth : v ∈ Uᗮ := (Submodule.isOrtho_iff_le.mp horth.symm) hv
    have hu_orth : u ∈ Uᗮ := by
      have : u = (u + v) - v := by abel
      rw [this]; exact Uᗮ.sub_mem hx hv_orth
    have hu0 : u = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal U u).mp hu_orth u hu)
    simpa [hu0] using hv
  · exact Submodule.isOrtho_iff_le.mp horth.symm

private lemma orth_spinSector_4_2 :
    (spinSector 4 2)ᗮ = spinSector 4 0 ⊔ spinSector 4 4 := by
  have hfin := CollectiveDFS.dfs_finrank 4
  have h02 : spinSector 4 2 ⟂ spinSector 4 0 :=
    hfin.2.1 2 0 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  have h42 : spinSector 4 2 ⟂ spinSector 4 4 :=
    hfin.2.1 2 4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  refine orth_eq_of_isOrtho_sup_top _ _ ?_ ?_
  · rw [Submodule.isOrtho_iff_le, Submodule.le_orthogonal_iff_le_orthogonal]
    exact sup_le (Submodule.isOrtho_iff_le.mp h02.symm) (Submodule.isOrtho_iff_le.mp h42.symm)
  · rw [eq_top_iff, ← hfin.2.2.1]
    refine iSup₂_le fun j2 hj2 => ?_
    have hj : j2 = 0 ∨ j2 = 2 ∨ j2 = 4 := by rcases hj2 with ⟨h1, h2⟩; omega
    rcases hj with rfl | rfl | rfl
    · exact le_trans le_sup_left le_sup_right
    · exact le_sup_left
    · exact le_trans le_sup_right le_sup_right

private lemma orth_spinSector_4_0 :
    (spinSector 4 0)ᗮ = spinSector 4 2 ⊔ spinSector 4 4 := by
  have hfin := CollectiveDFS.dfs_finrank 4
  have h02 : spinSector 4 0 ⟂ spinSector 4 2 :=
    hfin.2.1 0 2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  have h04 : spinSector 4 0 ⟂ spinSector 4 4 :=
    hfin.2.1 0 4 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
  refine orth_eq_of_isOrtho_sup_top _ _ ?_ ?_
  · rw [Submodule.isOrtho_iff_le, Submodule.le_orthogonal_iff_le_orthogonal]
    exact sup_le (Submodule.isOrtho_iff_le.mp h02.symm) (Submodule.isOrtho_iff_le.mp h04.symm)
  · rw [eq_top_iff, ← hfin.2.2.1]
    refine iSup₂_le fun j2 hj2 => ?_
    have hj : j2 = 0 ∨ j2 = 2 ∨ j2 = 4 := by rcases hj2 with ⟨h1, h2⟩; omega
    rcases hj with rfl | rfl | rfl
    · exact le_sup_left
    · exact le_trans le_sup_left le_sup_right
    · exact le_trans le_sup_right le_sup_right

private lemma sectorSet_zero (n j2 : ℕ) : (0 : Matrix (Qubits n) (Qubits n) ℂ) ∈ sectorSet n j2 :=
  ⟨by simp [Matrix.IsHermitian], by simp, by simp, by simp⟩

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

private lemma sectorSet_hComm {j2 : ℕ} {H K : Matrix (Qubits 4) (Qubits 4) ℂ}
    (hH : H ∈ sectorSet 4 j2) (hK : K ∈ sectorSet 4 j2) :
    hComm H K ∈ sectorSet 4 j2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (Complex.I • (H * K - K * H))ᴴ = Complex.I • (H * K - K * H)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hH.1.eq, hK.1.eq, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]
  · have heq : Complex.I • hComm H K = ⁅Complex.I • H, Complex.I • K⁆ := by
      change Complex.I • (Complex.I • (H * K - K * H)) =
        (Complex.I • H) * (Complex.I • K) - (Complex.I • K) * (Complex.I • H)
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
      ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq]
    exact (exchangeLie 4).lie_mem hH.2.1 hK.2.1
  · intro ψ hψ
    simp only [hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hH.2.2.1 ψ hψ, hK.2.2.1 ψ hψ, map_zero, sub_self, smul_zero]
  · rw [hComm, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]

private lemma sz_ket_four (b : Qubits 4) :
    Matrix.toEuclideanLin ((1 / 2 : ℂ) • partialS 4 4 2) (ket b) =
      (((if b 0 then (-1 : ℂ) else 1) + (if b 1 then (-1 : ℂ) else 1) +
        (if b 2 then (-1 : ℂ) else 1) + (if b 3 then (-1 : ℂ) else 1)) / 2) • ket b := by
  have hon : ∀ j : Fin 4, Matrix.toEuclideanLin (onWire j (pauli 2)) (ket b) =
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
        by_cases hall : ∀ k : Fin 4, k ≠ j → x k = b k
        · rw [if_pos hall]
          have hneq : x j ≠ b j := by
            intro heq; apply hxb; ext k; by_cases hkj : k = j
            · subst hkj; exact heq
            · exact hall k hkj
          cases h1 : x j <;> cases h2 : b j <;> simp_all [pauli, pauliZ]
        · rw [if_neg hall]
    · intro y _ hyb; simp [hyb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hS : partialS 4 4 2 =
      onWire (0 : Fin 4) (pauli 2) + onWire (1 : Fin 4) (pauli 2) +
      onWire (2 : Fin 4) (pauli 2) + onWire (3 : Fin 4) (pauli 2) := by
    have hfilt : Finset.univ.filter (fun i : Fin 4 => (i : ℕ) < 4) = {(0 : Fin 4), 1, 2, 3} := by
      decide
    rw [partialS, hfilt]
    simp [add_assoc]
  rw [map_smul, LinearMap.smul_apply, hS, map_add, map_add, map_add,
    LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply,
    hon 0, hon 1, hon 2, hon 3, ← add_smul, ← add_smul, ← add_smul, smul_smul]
  congr 1; ring

private lemma ket_mem_sz_four (b : Qubits 4) (m2 : ℤ)
    (h : ((if b 0 then (-1 : ℂ) else 1) + (if b 1 then (-1 : ℂ) else 1) +
        (if b 2 then (-1 : ℂ) else 1) + (if b 3 then (-1 : ℂ) else 1)) / 2 = (m2 : ℂ) / 2) :
    ket b ∈ szEigenspace 4 m2 := by
  simp only [szEigenspace, LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero]
  rw [sz_ket_four, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, h]

private lemma ket_inner_four (x y : Qubits 4) :
    inner ℂ (ket x) (ket y) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h; simp [ket]
  · simp [ket, EuclideanSpace.inner_single_left, h]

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
      refine Finset.sum_congr rfl fun k _ => by simp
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
        have hkj0 : inner ℂ (v k) (v j) = 0 := by
          simpa [hkj] using (orthonormal_iff_ite.mp hon) k j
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
        refine Finset.sum_congr rfl fun x _ => by simp [mul_comm]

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

/-! ### Explicit orthonormal bases of `dfs 4 0 0` and `dfs 4 2 m2` -/

private lemma finrank_4_4 (m2 : ℤ) (hm : LegalM 4 m2) :
    Module.finrank ℂ (dfs 4 4 m2) = 1 := by
  have h := (CollectiveDFS.dfs_finrank 4).1 4 ⟨by omega, by omega⟩ m2 hm
  norm_num [Nat.factorial] at h
  omega

private lemma finrank_4_2 (m2 : ℤ) (hm : LegalM 2 m2) :
    Module.finrank ℂ (dfs 4 2 m2) = 3 := by
  have h := (CollectiveDFS.dfs_finrank 4).1 2 ⟨by omega, by omega⟩ m2 hm
  norm_num [Nat.factorial] at h
  omega

private lemma finrank_4_0 : Module.finrank ℂ (dfs 4 0 0) = 2 := by
  have h := (CollectiveDFS.dfs_finrank 4).1 0 ⟨by omega, by omega⟩ 0 ⟨by simp, by simp⟩
  norm_num [Nat.factorial] at h
  omega

private lemma basis_dfs_4_0 :
    ∃ u0 ∈ dfs 4 0 0, ∃ v0 ∈ dfs 4 0 0, Orthonormal ℂ ![u0, v0] ∧
      Matrix.toEuclideanLin E01 u0 = -u0 ∧ Matrix.toEuclideanLin E23 u0 = -u0 ∧
      Matrix.toEuclideanLin E01 v0 = v0 ∧ Matrix.toEuclideanLin E23 v0 = v0 ∧
      Matrix.toEuclideanLin E02 u0 = (1 / 2 : ℂ) • u0 - ((Real.sqrt 3 : ℂ) / 2) • v0 ∧
      Matrix.toEuclideanLin E13 u0 = (1 / 2 : ℂ) • u0 - ((Real.sqrt 3 : ℂ) / 2) • v0 ∧
      Matrix.toEuclideanLin E02 v0 = -((Real.sqrt 3 : ℂ) / 2) • u0 - (1 / 2 : ℂ) • v0 ∧
      Matrix.toEuclideanLin E13 v0 = -((Real.sqrt 3 : ℂ) / 2) • u0 - (1 / 2 : ℂ) • v0 ∧
      Matrix.toEuclideanLin E03 u0 = Matrix.toEuclideanLin E12 u0 ∧
      Matrix.toEuclideanLin E03 v0 = Matrix.toEuclideanLin E12 v0 := by
  let k1100 : Qubits 4 := ![true, true, false, false]
  let k0011 : Qubits 4 := ![false, false, true, true]
  let k1010 : Qubits 4 := ![true, false, true, false]
  let k0101 : Qubits 4 := ![false, true, false, true]
  let k1001 : Qubits 4 := ![true, false, false, true]
  let k0110 : Qubits 4 := ![false, true, true, false]
  let va : EuclideanSpace ℂ (Qubits 4) := ket k1100 + ket k0011
  let vb : EuclideanSpace ℂ (Qubits 4) := ket k1010 + ket k0101
  let vc : EuclideanSpace ℂ (Qubits 4) := ket k1001 + ket k0110
  have hsz : ∀ b ∈ ({k1100, k0011, k1010, k0101, k1001, k0110} : Set (Qubits 4)),
      ket b ∈ szEigenspace 4 0 := by
    intro b hb
    apply ket_mem_sz_four
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [k1100, k0011, k1010, k0101, k1001, k0110] <;> norm_num
  have hva_sz : va ∈ szEigenspace 4 0 :=
    (szEigenspace 4 0).add_mem (hsz _ (by simp)) (hsz _ (by simp))
  have hvb_sz : vb ∈ szEigenspace 4 0 :=
    (szEigenspace 4 0).add_mem (hsz _ (by simp)) (hsz _ (by simp))
  have hvc_sz : vc ∈ szEigenspace 4 0 :=
    (szEigenspace 4 0).add_mem (hsz _ (by simp)) (hsz _ (by simp))
  have hE01_a : Matrix.toEuclideanLin E01 va = va := by
    simp only [va, E01, map_add, exchange_ket]
    have h1 : k1100 ∘ Equiv.swap (0 : Fin 4) 1 = k1100 := by decide
    have h2 : k0011 ∘ Equiv.swap (0 : Fin 4) 1 = k0011 := by decide
    rw [h1, h2]
  have hE01_b : Matrix.toEuclideanLin E01 vb = vc := by
    simp only [vb, vc, E01, map_add, exchange_ket]
    have h1 : k1010 ∘ Equiv.swap (0 : Fin 4) 1 = k0110 := by decide
    have h2 : k0101 ∘ Equiv.swap (0 : Fin 4) 1 = k1001 := by decide
    rw [h1, h2, add_comm]
  have hE01_c : Matrix.toEuclideanLin E01 vc = vb := by
    simp only [vb, vc, E01, map_add, exchange_ket]
    have h1 : k1001 ∘ Equiv.swap (0 : Fin 4) 1 = k0101 := by decide
    have h2 : k0110 ∘ Equiv.swap (0 : Fin 4) 1 = k1010 := by decide
    rw [h1, h2, add_comm]
  have hE23_a : Matrix.toEuclideanLin E23 va = va := by
    simp only [va, E23, map_add, exchange_ket]
    have h1 : k1100 ∘ Equiv.swap (2 : Fin 4) 3 = k1100 := by decide
    have h2 : k0011 ∘ Equiv.swap (2 : Fin 4) 3 = k0011 := by decide
    rw [h1, h2]
  have hE23_b : Matrix.toEuclideanLin E23 vb = vc := by
    simp only [vb, vc, E23, map_add, exchange_ket]
    have h1 : k1010 ∘ Equiv.swap (2 : Fin 4) 3 = k1001 := by decide
    have h2 : k0101 ∘ Equiv.swap (2 : Fin 4) 3 = k0110 := by decide
    rw [h1, h2]
  have hE23_c : Matrix.toEuclideanLin E23 vc = vb := by
    simp only [vb, vc, E23, map_add, exchange_ket]
    have h1 : k1001 ∘ Equiv.swap (2 : Fin 4) 3 = k1010 := by decide
    have h2 : k0110 ∘ Equiv.swap (2 : Fin 4) 3 = k0101 := by decide
    rw [h1, h2]
  have hE02_a : Matrix.toEuclideanLin E02 va = vc := by
    simp only [va, vc, E02, map_add, exchange_ket]
    have h1 : k1100 ∘ Equiv.swap (0 : Fin 4) 2 = k0110 := by decide
    have h2 : k0011 ∘ Equiv.swap (0 : Fin 4) 2 = k1001 := by decide
    rw [h1, h2, add_comm]
  have hE02_b : Matrix.toEuclideanLin E02 vb = vb := by
    simp only [vb, E02, map_add, exchange_ket]
    have h1 : k1010 ∘ Equiv.swap (0 : Fin 4) 2 = k1010 := by decide
    have h2 : k0101 ∘ Equiv.swap (0 : Fin 4) 2 = k0101 := by decide
    rw [h1, h2]
  have hE02_c : Matrix.toEuclideanLin E02 vc = va := by
    simp only [va, vc, E02, map_add, exchange_ket]
    have h1 : k1001 ∘ Equiv.swap (0 : Fin 4) 2 = k0011 := by decide
    have h2 : k0110 ∘ Equiv.swap (0 : Fin 4) 2 = k1100 := by decide
    rw [h1, h2, add_comm]
  have hE13_a : Matrix.toEuclideanLin E13 va = vc := by
    simp only [va, vc, E13, map_add, exchange_ket]
    have h1 : k1100 ∘ Equiv.swap (1 : Fin 4) 3 = k1001 := by decide
    have h2 : k0011 ∘ Equiv.swap (1 : Fin 4) 3 = k0110 := by decide
    rw [h1, h2]
  have hE13_b : Matrix.toEuclideanLin E13 vb = vb := by
    simp only [vb, E13, map_add, exchange_ket]
    have h1 : k1010 ∘ Equiv.swap (1 : Fin 4) 3 = k1010 := by decide
    have h2 : k0101 ∘ Equiv.swap (1 : Fin 4) 3 = k0101 := by decide
    rw [h1, h2]
  have hE13_c : Matrix.toEuclideanLin E13 vc = va := by
    simp only [va, vc, E13, map_add, exchange_ket]
    have h1 : k1001 ∘ Equiv.swap (1 : Fin 4) 3 = k1100 := by decide
    have h2 : k0110 ∘ Equiv.swap (1 : Fin 4) 3 = k0011 := by decide
    rw [h1, h2]
  have hE03_a : Matrix.toEuclideanLin E03 va = vb := by
    simp only [va, vb, E03, map_add, exchange_ket]
    have h1 : k1100 ∘ Equiv.swap (0 : Fin 4) 3 = k0101 := by decide
    have h2 : k0011 ∘ Equiv.swap (0 : Fin 4) 3 = k1010 := by decide
    rw [h1, h2, add_comm]
  have hE03_b : Matrix.toEuclideanLin E03 vb = va := by
    simp only [va, vb, E03, map_add, exchange_ket]
    have h1 : k1010 ∘ Equiv.swap (0 : Fin 4) 3 = k0011 := by decide
    have h2 : k0101 ∘ Equiv.swap (0 : Fin 4) 3 = k1100 := by decide
    rw [h1, h2, add_comm]
  have hE03_c : Matrix.toEuclideanLin E03 vc = vc := by
    simp only [vc, E03, map_add, exchange_ket]
    have h1 : k1001 ∘ Equiv.swap (0 : Fin 4) 3 = k1001 := by decide
    have h2 : k0110 ∘ Equiv.swap (0 : Fin 4) 3 = k0110 := by decide
    rw [h1, h2]
  have hE12_a : Matrix.toEuclideanLin E12 va = vb := by
    simp only [va, vb, E12, map_add, exchange_ket]
    have h1 : k1100 ∘ Equiv.swap (1 : Fin 4) 2 = k1010 := by decide
    have h2 : k0011 ∘ Equiv.swap (1 : Fin 4) 2 = k0101 := by decide
    rw [h1, h2]
  have hE12_b : Matrix.toEuclideanLin E12 vb = va := by
    simp only [va, vb, E12, map_add, exchange_ket]
    have h1 : k1010 ∘ Equiv.swap (1 : Fin 4) 2 = k1100 := by decide
    have h2 : k0101 ∘ Equiv.swap (1 : Fin 4) 2 = k0011 := by decide
    rw [h1, h2]
  have hE12_c : Matrix.toEuclideanLin E12 vc = vc := by
    simp only [vc, E12, map_add, exchange_ket]
    have h1 : k1001 ∘ Equiv.swap (1 : Fin 4) 2 = k1001 := by decide
    have h2 : k0110 ∘ Equiv.swap (1 : Fin 4) 2 = k0110 := by decide
    rw [h1, h2]
  let u0 : EuclideanSpace ℂ (Qubits 4) := (1 / 2 : ℂ) • (vb - vc)
  let v0 : EuclideanSpace ℂ (Qubits 4) := (1 / (2 * (Real.sqrt 3 : ℂ))) • ((2 : ℂ) • va - vb - vc)
  have hsqrt3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  have hE01_u : Matrix.toEuclideanLin E01 u0 = -u0 := by
    simp only [u0, map_smul, map_sub, hE01_b, hE01_c]; module
  have hE23_u : Matrix.toEuclideanLin E23 u0 = -u0 := by
    simp only [u0, map_smul, map_sub, hE23_b, hE23_c]; module
  have hE01_v : Matrix.toEuclideanLin E01 v0 = v0 := by
    simp only [v0, map_smul, map_sub, hE01_a, hE01_b, hE01_c]; module
  have hE23_v : Matrix.toEuclideanLin E23 v0 = v0 := by
    simp only [v0, map_smul, map_sub, hE23_a, hE23_b, hE23_c]; module
  have hE02_u : Matrix.toEuclideanLin E02 u0 = (1 / 2 : ℂ) • u0 - ((Real.sqrt 3 : ℂ) / 2) • v0 := by
    simp only [u0, v0, map_smul, map_sub, hE02_b, hE02_c, smul_smul]
    have hc1 : (Real.sqrt 3 : ℂ) / 2 * (1 / (2 * (Real.sqrt 3 : ℂ))) = 1 / 4 := by
      field_simp [hs3_ne]; norm_num
    rw [hc1]
    module
  have hE13_u : Matrix.toEuclideanLin E13 u0 = (1 / 2 : ℂ) • u0 - ((Real.sqrt 3 : ℂ) / 2) • v0 := by
    rw [← hE02_u]
    simp only [u0, map_smul, map_sub, hE02_b, hE02_c, hE13_b, hE13_c]
  have hE02_v : Matrix.toEuclideanLin E02 v0 =
      -((Real.sqrt 3 : ℂ) / 2) • u0 - (1 / 2 : ℂ) • v0 := by
    simp only [u0, v0, map_smul, map_sub, hE02_a, hE02_b, hE02_c, smul_smul]
    have hc : -(Real.sqrt 3 : ℂ) / 2 * (1 / 2) = -(3 / (4 * (Real.sqrt 3 : ℂ))) := by
      rw [← hsqrt3]; field_simp [hs3_ne]; ring
    have hc' : -(Real.sqrt 3 / 2) * (1 / 2 : ℂ) = -(3 / (4 * (Real.sqrt 3 : ℂ))) := by
      rw [← hc]; ring
    rw [hc']
    module
  have hE13_v : Matrix.toEuclideanLin E13 v0 =
      -((Real.sqrt 3 : ℂ) / 2) • u0 - (1 / 2 : ℂ) • v0 := by
    rw [← hE02_v]
    simp only [v0, map_smul, map_sub, hE02_a, hE02_b, hE02_c, hE13_a, hE13_b, hE13_c]
  have hE03_12_u : Matrix.toEuclideanLin E03 u0 = Matrix.toEuclideanLin E12 u0 := by
    simp only [u0, map_smul, map_sub, hE03_b, hE03_c, hE12_b, hE12_c]
  have hE03_12_v : Matrix.toEuclideanLin E03 v0 = Matrix.toEuclideanLin E12 v0 := by
    simp only [v0, map_smul, map_sub, hE03_a, hE03_b, hE03_c, hE12_a, hE12_b, hE12_c]
  have hC4_u : Matrix.toEuclideanLin C4 u0 = 0 := by
    simp only [C4, map_add, LinearMap.add_apply, u0, map_smul, map_sub,
      hE01_b, hE01_c, hE02_b, hE02_c, hE03_b, hE03_c, hE12_b, hE12_c, hE13_b, hE13_c,
      hE23_b, hE23_c]
    module
  have hC4_v : Matrix.toEuclideanLin C4 v0 = 0 := by
    simp only [C4, map_add, LinearMap.add_apply, v0, map_smul, map_sub,
      hE01_a, hE01_b, hE01_c, hE02_a, hE02_b, hE02_c, hE03_a, hE03_b, hE03_c,
      hE12_a, hE12_b, hE12_c, hE13_a, hE13_b, hE13_c, hE23_a, hE23_b, hE23_c]
    module
  have hu_mem : u0 ∈ dfs 4 0 0 := by
    refine ⟨(mem_spinSector_4_iff 0 u0).mpr (by simpa using hC4_u), ?_⟩
    exact (szEigenspace 4 0).smul_mem _ ((szEigenspace 4 0).sub_mem hvb_sz hvc_sz)
  have hv_mem : v0 ∈ dfs 4 0 0 := by
    refine ⟨(mem_spinSector_4_iff 0 v0).mpr (by simpa using hC4_v), ?_⟩
    exact (szEigenspace 4 0).smul_mem _ ((szEigenspace 4 0).sub_mem
      ((szEigenspace 4 0).sub_mem ((szEigenspace 4 0).smul_mem _ hva_sz) hvb_sz) hvc_sz)
  have haa : inner ℂ va va = 2 := by
    dsimp only [va]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [ket_inner_four, if_true, if_false,
      show k1100 ≠ k0011 by decide, show k0011 ≠ k1100 by decide]
    norm_num
  have hbb : inner ℂ vb vb = 2 := by
    dsimp only [vb]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [ket_inner_four, if_true, if_false,
      show k1010 ≠ k0101 by decide, show k0101 ≠ k1010 by decide]
    norm_num
  have hcc : inner ℂ vc vc = 2 := by
    dsimp only [vc]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [ket_inner_four, if_true, if_false,
      show k1001 ≠ k0110 by decide, show k0110 ≠ k1001 by decide]
    norm_num
  have hab : inner ℂ va vb = 0 := by
    simp [va, vb, inner_add_left, inner_add_right, ket_inner_four,
      show k1100 ≠ k1010 by decide, show k1100 ≠ k0101 by decide,
      show k0011 ≠ k1010 by decide, show k0011 ≠ k0101 by decide]
  have hac : inner ℂ va vc = 0 := by
    simp [va, vc, inner_add_left, inner_add_right, ket_inner_four,
      show k1100 ≠ k1001 by decide, show k1100 ≠ k0110 by decide,
      show k0011 ≠ k1001 by decide, show k0011 ≠ k0110 by decide]
  have hbc : inner ℂ vb vc = 0 := by
    simp [vb, vc, inner_add_left, inner_add_right, ket_inner_four,
      show k1010 ≠ k1001 by decide, show k1010 ≠ k0110 by decide,
      show k0101 ≠ k1001 by decide, show k0101 ≠ k0110 by decide]
  have hba : inner ℂ vb va = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have hca : inner ℂ vc va = 0 := by rw [← inner_conj_symm, hac, map_zero]
  have hcb : inner ℂ vc vb = 0 := by rw [← inner_conj_symm, hbc, map_zero]
  have hon : Orthonormal ℂ ![u0, v0] := by
    rw [orthonormal_iff_ite]
    intro i j
    have hc12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
    have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by rw [map_ofNat]
    have hcs : (starRingEnd ℂ) (1 / (2 * (Real.sqrt 3 : ℂ))) = 1 / (2 * (Real.sqrt 3 : ℂ)) := by
      rw [map_div₀, map_one, map_mul, hc2, Complex.conj_ofReal]
    fin_cases i <;> fin_cases j
    · change inner ℂ u0 u0 = 1
      simp only [u0, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        hbb, hcc, hbc, hcb, hc12]
      norm_num
    · change inner ℂ u0 v0 = 0
      simp only [u0, v0, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        haa, hbb, hcc, hab, hac, hbc, hba, hca, hcb, hc12, hcs, hc2]
      ring
    · change inner ℂ v0 u0 = 0
      simp only [u0, v0, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        haa, hbb, hcc, hab, hac, hbc, hba, hca, hcb, hc12, hcs, hc2]
      ring
    · change inner ℂ v0 v0 = 1
      simp only [v0, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        haa, hbb, hcc, hab, hac, hbc, hba, hca, hcb, hcs, hc2]
      have : (1 / (2 * (Real.sqrt 3 : ℂ))) *
          (2 * (1 / (2 * (Real.sqrt 3 : ℂ)) * (2 * 2 - 0 - 0)) -
            1 / (2 * (Real.sqrt 3 : ℂ)) * (2 * 0 - 2 - 0) -
            1 / (2 * (Real.sqrt 3 : ℂ)) * (2 * 0 - 0 - 2)) =
          12 / (4 * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ))) := by ring
      rw [this, hsqrt3]; norm_num
  exact ⟨u0, hu_mem, v0, hv_mem, hon, hE01_u, hE23_u, hE01_v, hE23_v,
    hE02_u, hE13_u, hE02_v, hE13_v, hE03_12_u, hE03_12_v⟩

private lemma basis_dfs_4_2_pm (m2 : ℤ) (hm : m2 = 2 ∨ m2 = -2) :
    ∃ e1 ∈ dfs 4 2 m2, ∃ e2 ∈ dfs 4 2 m2, ∃ e3 ∈ dfs 4 2 m2, Orthonormal ℂ ![e1, e2, e3] ∧
      Matrix.toEuclideanLin E01 e1 = e1 ∧ Matrix.toEuclideanLin E23 e1 = e1 ∧
      Matrix.toEuclideanLin E01 e2 = -e3 ∧ Matrix.toEuclideanLin E23 e2 = e3 ∧
      Matrix.toEuclideanLin E01 e3 = -e2 ∧ Matrix.toEuclideanLin E23 e3 = e2 ∧
      Matrix.toEuclideanLin E02 e1 = -e3 ∧ Matrix.toEuclideanLin E13 e1 = e3 ∧
      Matrix.toEuclideanLin E02 e2 = e2 ∧ Matrix.toEuclideanLin E13 e2 = e2 ∧
      Matrix.toEuclideanLin E02 e3 = -e1 ∧ Matrix.toEuclideanLin E13 e3 = e1 ∧
      Matrix.toEuclideanLin E03 e1 = -e2 ∧ Matrix.toEuclideanLin E12 e1 = e2 ∧
      Matrix.toEuclideanLin E03 e2 = -e1 ∧ Matrix.toEuclideanLin E12 e2 = e1 ∧
      Matrix.toEuclideanLin E03 e3 = e3 ∧ Matrix.toEuclideanLin E12 e3 = e3 := by
  let s : Bool := decide (m2 = -2)
  let b0 : Qubits 4 := ![!s, s, s, s]
  let b1 : Qubits 4 := ![s, !s, s, s]
  let b2 : Qubits 4 := ![s, s, !s, s]
  let b3 : Qubits 4 := ![s, s, s, !s]
  have h01 : b0 ≠ b1 := by intro h; have := congrFun h 0; cases s <;> simp [b0, b1] at this
  have h02 : b0 ≠ b2 := by intro h; have := congrFun h 0; cases s <;> simp [b0, b2] at this
  have h03 : b0 ≠ b3 := by intro h; have := congrFun h 0; cases s <;> simp [b0, b3] at this
  have h12 : b1 ≠ b2 := by intro h; have := congrFun h 1; cases s <;> simp [b1, b2] at this
  have h13 : b1 ≠ b3 := by intro h; have := congrFun h 1; cases s <;> simp [b1, b3] at this
  have h23 : b2 ≠ b3 := by intro h; have := congrFun h 2; cases s <;> simp [b2, b3] at this
  have hs01 : b0 ∘ Equiv.swap (0 : Fin 4) 1 = b1 ∧ b1 ∘ Equiv.swap (0 : Fin 4) 1 = b0 ∧
      b2 ∘ Equiv.swap (0 : Fin 4) 1 = b2 ∧ b3 ∘ Equiv.swap (0 : Fin 4) 1 = b3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [b0, b1, b2, b3, Equiv.swap_apply_def]
  have hs23 : b0 ∘ Equiv.swap (2 : Fin 4) 3 = b0 ∧ b1 ∘ Equiv.swap (2 : Fin 4) 3 = b1 ∧
      b2 ∘ Equiv.swap (2 : Fin 4) 3 = b3 ∧ b3 ∘ Equiv.swap (2 : Fin 4) 3 = b2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [b0, b1, b2, b3, Equiv.swap_apply_def]
  have hs02 : b0 ∘ Equiv.swap (0 : Fin 4) 2 = b2 ∧ b1 ∘ Equiv.swap (0 : Fin 4) 2 = b1 ∧
      b2 ∘ Equiv.swap (0 : Fin 4) 2 = b0 ∧ b3 ∘ Equiv.swap (0 : Fin 4) 2 = b3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [b0, b1, b2, b3, Equiv.swap_apply_def]
  have hs13 : b0 ∘ Equiv.swap (1 : Fin 4) 3 = b0 ∧ b1 ∘ Equiv.swap (1 : Fin 4) 3 = b3 ∧
      b2 ∘ Equiv.swap (1 : Fin 4) 3 = b2 ∧ b3 ∘ Equiv.swap (1 : Fin 4) 3 = b1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [b0, b1, b2, b3, Equiv.swap_apply_def]
  have hs03 : b0 ∘ Equiv.swap (0 : Fin 4) 3 = b3 ∧ b1 ∘ Equiv.swap (0 : Fin 4) 3 = b1 ∧
      b2 ∘ Equiv.swap (0 : Fin 4) 3 = b2 ∧ b3 ∘ Equiv.swap (0 : Fin 4) 3 = b0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [b0, b1, b2, b3, Equiv.swap_apply_def]
  have hs12 : b0 ∘ Equiv.swap (1 : Fin 4) 2 = b0 ∧ b1 ∘ Equiv.swap (1 : Fin 4) 2 = b2 ∧
      b2 ∘ Equiv.swap (1 : Fin 4) 2 = b1 ∧ b3 ∘ Equiv.swap (1 : Fin 4) 2 = b3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [b0, b1, b2, b3, Equiv.swap_apply_def]
  have hsz : ∀ b ∈ ({b0, b1, b2, b3} : Set (Qubits 4)), ket b ∈ szEigenspace 4 m2 := by
    intro b hb
    apply ket_mem_sz_four
    rcases hm with rfl | rfl <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      simp [s, b0, b1, b2, b3] <;> norm_num
  let e1 : EuclideanSpace ℂ (Qubits 4) := (1 / 2 : ℂ) • (ket b0 + ket b1 - ket b2 - ket b3)
  let e2 : EuclideanSpace ℂ (Qubits 4) := (1 / 2 : ℂ) • (ket b0 - ket b1 + ket b2 - ket b3)
  let e3 : EuclideanSpace ℂ (Qubits 4) := (1 / 2 : ℂ) • (ket b0 - ket b1 - ket b2 + ket b3)
  have hE01_1 : Matrix.toEuclideanLin E01 e1 = e1 := by
    simp only [e1, E01, map_smul, map_add, map_sub, exchange_ket, hs01.1, hs01.2.1, hs01.2.2.1, hs01.2.2.2]; module
  have hE23_1 : Matrix.toEuclideanLin E23 e1 = e1 := by
    simp only [e1, E23, map_smul, map_add, map_sub, exchange_ket, hs23.1, hs23.2.1, hs23.2.2.1, hs23.2.2.2]; module
  have hE01_2 : Matrix.toEuclideanLin E01 e2 = -e3 := by
    simp only [e2, e3, E01, map_smul, map_add, map_sub, exchange_ket, hs01.1, hs01.2.1, hs01.2.2.1, hs01.2.2.2]; module
  have hE23_2 : Matrix.toEuclideanLin E23 e2 = e3 := by
    simp only [e2, e3, E23, map_smul, map_add, map_sub, exchange_ket, hs23.1, hs23.2.1, hs23.2.2.1, hs23.2.2.2]; module
  have hE01_3 : Matrix.toEuclideanLin E01 e3 = -e2 := by
    simp only [e2, e3, E01, map_smul, map_add, map_sub, exchange_ket, hs01.1, hs01.2.1, hs01.2.2.1, hs01.2.2.2]; module
  have hE23_3 : Matrix.toEuclideanLin E23 e3 = e2 := by
    simp only [e2, e3, E23, map_smul, map_add, map_sub, exchange_ket, hs23.1, hs23.2.1, hs23.2.2.1, hs23.2.2.2]; module
  have hE02_1 : Matrix.toEuclideanLin E02 e1 = -e3 := by
    simp only [e1, e3, E02, map_smul, map_add, map_sub, exchange_ket, hs02.1, hs02.2.1, hs02.2.2.1, hs02.2.2.2]; module
  have hE13_1 : Matrix.toEuclideanLin E13 e1 = e3 := by
    simp only [e1, e3, E13, map_smul, map_add, map_sub, exchange_ket, hs13.1, hs13.2.1, hs13.2.2.1, hs13.2.2.2]; module
  have hE02_2 : Matrix.toEuclideanLin E02 e2 = e2 := by
    simp only [e2, E02, map_smul, map_add, map_sub, exchange_ket, hs02.1, hs02.2.1, hs02.2.2.1, hs02.2.2.2]; module
  have hE13_2 : Matrix.toEuclideanLin E13 e2 = e2 := by
    simp only [e2, E13, map_smul, map_add, map_sub, exchange_ket, hs13.1, hs13.2.1, hs13.2.2.1, hs13.2.2.2]; module
  have hE02_3 : Matrix.toEuclideanLin E02 e3 = -e1 := by
    simp only [e1, e3, E02, map_smul, map_add, map_sub, exchange_ket, hs02.1, hs02.2.1, hs02.2.2.1, hs02.2.2.2]; module
  have hE13_3 : Matrix.toEuclideanLin E13 e3 = e1 := by
    simp only [e1, e3, E13, map_smul, map_add, map_sub, exchange_ket, hs13.1, hs13.2.1, hs13.2.2.1, hs13.2.2.2]; module
  have hE03_1 : Matrix.toEuclideanLin E03 e1 = -e2 := by
    simp only [e1, e2, E03, map_smul, map_add, map_sub, exchange_ket, hs03.1, hs03.2.1, hs03.2.2.1, hs03.2.2.2]; module
  have hE12_1 : Matrix.toEuclideanLin E12 e1 = e2 := by
    simp only [e1, e2, E12, map_smul, map_add, map_sub, exchange_ket, hs12.1, hs12.2.1, hs12.2.2.1, hs12.2.2.2]; module
  have hE03_2 : Matrix.toEuclideanLin E03 e2 = -e1 := by
    simp only [e1, e2, E03, map_smul, map_add, map_sub, exchange_ket, hs03.1, hs03.2.1, hs03.2.2.1, hs03.2.2.2]; module
  have hE12_2 : Matrix.toEuclideanLin E12 e2 = e1 := by
    simp only [e1, e2, E12, map_smul, map_add, map_sub, exchange_ket, hs12.1, hs12.2.1, hs12.2.2.1, hs12.2.2.2]; module
  have hE03_3 : Matrix.toEuclideanLin E03 e3 = e3 := by
    simp only [e3, E03, map_smul, map_add, map_sub, exchange_ket, hs03.1, hs03.2.1, hs03.2.2.1, hs03.2.2.2]; module
  have hE12_3 : Matrix.toEuclideanLin E12 e3 = e3 := by
    simp only [e3, E12, map_smul, map_add, map_sub, exchange_ket, hs12.1, hs12.2.1, hs12.2.2.1, hs12.2.2.2]; module
  have h2val : (((2 : ℕ) : ℂ) / 2) * (((2 : ℕ) : ℂ) / 2 + 1) = 2 := by norm_num
  have he1_mem : e1 ∈ dfs 4 2 m2 := by
    refine ⟨(mem_spinSector_4_iff 2 e1).mpr ?_, ?_⟩
    · rw [h2val]; simp only [C4, map_add, LinearMap.add_apply, hE01_1, hE02_1, hE03_1, hE12_1, hE13_1, hE23_1]; module
    · exact (szEigenspace 4 m2).smul_mem _ ((szEigenspace 4 m2).sub_mem
        ((szEigenspace 4 m2).sub_mem ((szEigenspace 4 m2).add_mem (hsz _ (by simp)) (hsz _ (by simp)))
          (hsz _ (by simp))) (hsz _ (by simp)))
  have he2_mem : e2 ∈ dfs 4 2 m2 := by
    refine ⟨(mem_spinSector_4_iff 2 e2).mpr ?_, ?_⟩
    · rw [h2val]; simp only [C4, map_add, LinearMap.add_apply, hE01_2, hE02_2, hE03_2, hE12_2, hE13_2, hE23_2]; module
    · exact (szEigenspace 4 m2).smul_mem _ ((szEigenspace 4 m2).sub_mem
        ((szEigenspace 4 m2).add_mem ((szEigenspace 4 m2).sub_mem (hsz _ (by simp)) (hsz _ (by simp)))
          (hsz _ (by simp))) (hsz _ (by simp)))
  have he3_mem : e3 ∈ dfs 4 2 m2 := by
    refine ⟨(mem_spinSector_4_iff 2 e3).mpr ?_, ?_⟩
    · rw [h2val]; simp only [C4, map_add, LinearMap.add_apply, hE01_3, hE02_3, hE03_3, hE12_3, hE13_3, hE23_3]; module
    · exact (szEigenspace 4 m2).smul_mem _ ((szEigenspace 4 m2).add_mem
        ((szEigenspace 4 m2).sub_mem ((szEigenspace 4 m2).sub_mem (hsz _ (by simp)) (hsz _ (by simp)))
          (hsz _ (by simp))) (hsz _ (by simp)))
  have hon : Orthonormal ℂ ![e1, e2, e3] := by
    rw [orthonormal_iff_ite]
    have hc12 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
    have h0e : (![e1, e2, e3] : Fin 3 → EuclideanSpace ℂ (Qubits 4)) ⟨0, by decide⟩ = e1 := rfl
    have h1e : (![e1, e2, e3] : Fin 3 → EuclideanSpace ℂ (Qubits 4)) ⟨1, by decide⟩ = e2 := rfl
    have h2e : (![e1, e2, e3] : Fin 3 → EuclideanSpace ℂ (Qubits 4)) ⟨2, by decide⟩ = e3 := rfl
    intro i j
    fin_cases i <;> fin_cases j <;>
    · simp only [h0e, h1e, h2e, Fin.mk.injEq, Nat.reduceEqDiff, if_true, if_false]
      simp only [e1, e2, e3, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, ket_inner_four, hc12,
        h01, h01.symm, h02, h02.symm, h03, h03.symm, h12, h12.symm, h13, h13.symm, h23, h23.symm,
        if_true, if_false]
      norm_num
  exact ⟨e1, he1_mem, e2, he2_mem, e3, he3_mem, hon,
    hE01_1, hE23_1, hE01_2, hE23_2, hE01_3, hE23_3,
    hE02_1, hE13_1, hE02_2, hE13_2, hE02_3, hE13_3,
    hE03_1, hE12_1, hE03_2, hE12_2, hE03_3, hE12_3⟩

private lemma basis_dfs_4_2_zero :
    ∃ e1 ∈ dfs 4 2 0, ∃ e2 ∈ dfs 4 2 0, ∃ e3 ∈ dfs 4 2 0, Orthonormal ℂ ![e1, e2, e3] ∧
      Matrix.toEuclideanLin E01 e1 = e1 ∧ Matrix.toEuclideanLin E23 e1 = e1 ∧
      Matrix.toEuclideanLin E01 e2 = -e3 ∧ Matrix.toEuclideanLin E23 e2 = e3 ∧
      Matrix.toEuclideanLin E01 e3 = -e2 ∧ Matrix.toEuclideanLin E23 e3 = e2 ∧
      Matrix.toEuclideanLin E02 e1 = -e3 ∧ Matrix.toEuclideanLin E13 e1 = e3 ∧
      Matrix.toEuclideanLin E02 e2 = e2 ∧ Matrix.toEuclideanLin E13 e2 = e2 ∧
      Matrix.toEuclideanLin E02 e3 = -e1 ∧ Matrix.toEuclideanLin E13 e3 = e1 ∧
      Matrix.toEuclideanLin E03 e1 = -e2 ∧ Matrix.toEuclideanLin E12 e1 = e2 ∧
      Matrix.toEuclideanLin E03 e2 = -e1 ∧ Matrix.toEuclideanLin E12 e2 = e1 ∧
      Matrix.toEuclideanLin E03 e3 = e3 ∧ Matrix.toEuclideanLin E12 e3 = e3 := by
  let k1100 : Qubits 4 := ![true, true, false, false]
  let k0011 : Qubits 4 := ![false, false, true, true]
  let k1010 : Qubits 4 := ![true, false, true, false]
  let k0101 : Qubits 4 := ![false, true, false, true]
  let k1001 : Qubits 4 := ![true, false, false, true]
  let k0110 : Qubits 4 := ![false, true, true, false]
  have hsz : ∀ b ∈ ({k1100, k0011, k1010, k0101, k1001, k0110} : Set (Qubits 4)),
      ket b ∈ szEigenspace 4 0 := by
    intro b hb
    apply ket_mem_sz_four
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [k1100, k0011, k1010, k0101, k1001, k0110] <;> norm_num
  let e1 : EuclideanSpace ℂ (Qubits 4) := ((Real.sqrt 2 : ℂ)⁻¹) • (ket k1100 - ket k0011)
  let e2 : EuclideanSpace ℂ (Qubits 4) := ((Real.sqrt 2 : ℂ)⁻¹) • (ket k1010 - ket k0101)
  let e3 : EuclideanSpace ℂ (Qubits 4) := ((Real.sqrt 2 : ℂ)⁻¹) • (ket k1001 - ket k0110)
  have hE01_1 : Matrix.toEuclideanLin E01 e1 = e1 := by
    simp only [e1, E01, map_smul, map_sub, exchange_ket,
      show k1100 ∘ Equiv.swap (0 : Fin 4) 1 = k1100 by decide,
      show k0011 ∘ Equiv.swap (0 : Fin 4) 1 = k0011 by decide]
  have hE23_1 : Matrix.toEuclideanLin E23 e1 = e1 := by
    simp only [e1, E23, map_smul, map_sub, exchange_ket,
      show k1100 ∘ Equiv.swap (2 : Fin 4) 3 = k1100 by decide,
      show k0011 ∘ Equiv.swap (2 : Fin 4) 3 = k0011 by decide]
  have hE01_2 : Matrix.toEuclideanLin E01 e2 = -e3 := by
    simp only [e2, e3, E01, map_smul, map_sub, exchange_ket,
      show k1010 ∘ Equiv.swap (0 : Fin 4) 1 = k0110 by decide,
      show k0101 ∘ Equiv.swap (0 : Fin 4) 1 = k1001 by decide]; module
  have hE23_2 : Matrix.toEuclideanLin E23 e2 = e3 := by
    simp only [e2, e3, E23, map_smul, map_sub, exchange_ket,
      show k1010 ∘ Equiv.swap (2 : Fin 4) 3 = k1001 by decide,
      show k0101 ∘ Equiv.swap (2 : Fin 4) 3 = k0110 by decide]
  have hE01_3 : Matrix.toEuclideanLin E01 e3 = -e2 := by
    simp only [e2, e3, E01, map_smul, map_sub, exchange_ket,
      show k1001 ∘ Equiv.swap (0 : Fin 4) 1 = k0101 by decide,
      show k0110 ∘ Equiv.swap (0 : Fin 4) 1 = k1010 by decide]; module
  have hE23_3 : Matrix.toEuclideanLin E23 e3 = e2 := by
    simp only [e2, e3, E23, map_smul, map_sub, exchange_ket,
      show k1001 ∘ Equiv.swap (2 : Fin 4) 3 = k1010 by decide,
      show k0110 ∘ Equiv.swap (2 : Fin 4) 3 = k0101 by decide]
  have hE02_1 : Matrix.toEuclideanLin E02 e1 = -e3 := by
    simp only [e1, e3, E02, map_smul, map_sub, exchange_ket,
      show k1100 ∘ Equiv.swap (0 : Fin 4) 2 = k0110 by decide,
      show k0011 ∘ Equiv.swap (0 : Fin 4) 2 = k1001 by decide]; module
  have hE13_1 : Matrix.toEuclideanLin E13 e1 = e3 := by
    simp only [e1, e3, E13, map_smul, map_sub, exchange_ket,
      show k1100 ∘ Equiv.swap (1 : Fin 4) 3 = k1001 by decide,
      show k0011 ∘ Equiv.swap (1 : Fin 4) 3 = k0110 by decide]
  have hE02_2 : Matrix.toEuclideanLin E02 e2 = e2 := by
    simp only [e2, E02, map_smul, map_sub, exchange_ket,
      show k1010 ∘ Equiv.swap (0 : Fin 4) 2 = k1010 by decide,
      show k0101 ∘ Equiv.swap (0 : Fin 4) 2 = k0101 by decide]
  have hE13_2 : Matrix.toEuclideanLin E13 e2 = e2 := by
    simp only [e2, E13, map_smul, map_sub, exchange_ket,
      show k1010 ∘ Equiv.swap (1 : Fin 4) 3 = k1010 by decide,
      show k0101 ∘ Equiv.swap (1 : Fin 4) 3 = k0101 by decide]
  have hE02_3 : Matrix.toEuclideanLin E02 e3 = -e1 := by
    simp only [e1, e3, E02, map_smul, map_sub, exchange_ket,
      show k1001 ∘ Equiv.swap (0 : Fin 4) 2 = k0011 by decide,
      show k0110 ∘ Equiv.swap (0 : Fin 4) 2 = k1100 by decide]; module
  have hE13_3 : Matrix.toEuclideanLin E13 e3 = e1 := by
    simp only [e1, e3, E13, map_smul, map_sub, exchange_ket,
      show k1001 ∘ Equiv.swap (1 : Fin 4) 3 = k1100 by decide,
      show k0110 ∘ Equiv.swap (1 : Fin 4) 3 = k0011 by decide]
  have hE03_1 : Matrix.toEuclideanLin E03 e1 = -e2 := by
    simp only [e1, e2, E03, map_smul, map_sub, exchange_ket,
      show k1100 ∘ Equiv.swap (0 : Fin 4) 3 = k0101 by decide,
      show k0011 ∘ Equiv.swap (0 : Fin 4) 3 = k1010 by decide]; module
  have hE12_1 : Matrix.toEuclideanLin E12 e1 = e2 := by
    simp only [e1, e2, E12, map_smul, map_sub, exchange_ket,
      show k1100 ∘ Equiv.swap (1 : Fin 4) 2 = k1010 by decide,
      show k0011 ∘ Equiv.swap (1 : Fin 4) 2 = k0101 by decide]
  have hE03_2 : Matrix.toEuclideanLin E03 e2 = -e1 := by
    simp only [e1, e2, E03, map_smul, map_sub, exchange_ket,
      show k1010 ∘ Equiv.swap (0 : Fin 4) 3 = k0011 by decide,
      show k0101 ∘ Equiv.swap (0 : Fin 4) 3 = k1100 by decide]; module
  have hE12_2 : Matrix.toEuclideanLin E12 e2 = e1 := by
    simp only [e1, e2, E12, map_smul, map_sub, exchange_ket,
      show k1010 ∘ Equiv.swap (1 : Fin 4) 2 = k1100 by decide,
      show k0101 ∘ Equiv.swap (1 : Fin 4) 2 = k0011 by decide]
  have hE03_3 : Matrix.toEuclideanLin E03 e3 = e3 := by
    simp only [e3, E03, map_smul, map_sub, exchange_ket,
      show k1001 ∘ Equiv.swap (0 : Fin 4) 3 = k1001 by decide,
      show k0110 ∘ Equiv.swap (0 : Fin 4) 3 = k0110 by decide]
  have hE12_3 : Matrix.toEuclideanLin E12 e3 = e3 := by
    simp only [e3, E12, map_smul, map_sub, exchange_ket,
      show k1001 ∘ Equiv.swap (1 : Fin 4) 2 = k1001 by decide,
      show k0110 ∘ Equiv.swap (1 : Fin 4) 2 = k0110 by decide]
  have h2val : (((2 : ℕ) : ℂ) / 2) * (((2 : ℕ) : ℂ) / 2 + 1) = 2 := by norm_num
  have he1_mem : e1 ∈ dfs 4 2 0 := by
    refine ⟨(mem_spinSector_4_iff 2 e1).mpr ?_,
      (szEigenspace 4 0).smul_mem _ ((szEigenspace 4 0).sub_mem (hsz _ (by simp)) (hsz _ (by simp)))⟩
    rw [h2val]; simp only [C4, map_add, LinearMap.add_apply, hE01_1, hE02_1, hE03_1, hE12_1, hE13_1, hE23_1]; module
  have he2_mem : e2 ∈ dfs 4 2 0 := by
    refine ⟨(mem_spinSector_4_iff 2 e2).mpr ?_,
      (szEigenspace 4 0).smul_mem _ ((szEigenspace 4 0).sub_mem (hsz _ (by simp)) (hsz _ (by simp)))⟩
    rw [h2val]; simp only [C4, map_add, LinearMap.add_apply, hE01_2, hE02_2, hE03_2, hE12_2, hE13_2, hE23_2]; module
  have he3_mem : e3 ∈ dfs 4 2 0 := by
    refine ⟨(mem_spinSector_4_iff 2 e3).mpr ?_,
      (szEigenspace 4 0).smul_mem _ ((szEigenspace 4 0).sub_mem (hsz _ (by simp)) (hsz _ (by simp)))⟩
    rw [h2val]; simp only [C4, map_add, LinearMap.add_apply, hE01_3, hE02_3, hE03_3, hE12_3, hE13_3, hE23_3]; module
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  have hconj2 : (starRingEnd ℂ) ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  have hon : Orthonormal ℂ ![e1, e2, e3] := by
    rw [orthonormal_iff_ite]
    have h0e : (![e1, e2, e3] : Fin 3 → EuclideanSpace ℂ (Qubits 4)) ⟨0, by decide⟩ = e1 := rfl
    have h1e : (![e1, e2, e3] : Fin 3 → EuclideanSpace ℂ (Qubits 4)) ⟨1, by decide⟩ = e2 := rfl
    have h2e : (![e1, e2, e3] : Fin 3 → EuclideanSpace ℂ (Qubits 4)) ⟨2, by decide⟩ = e3 := rfl
    intro i j
    have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * 2 = 1 := by
      rw [sq, ← mul_inv, hsqrt2]; norm_num
    fin_cases i <;> fin_cases j <;>
    · simp only [h0e, h1e, h2e, Fin.mk.injEq, Nat.reduceEqDiff, if_true, if_false]
      simp only [e1, e2, e3, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        ket_inner_four, hconj2,
        show k1100 ≠ k0011 by decide, show k0011 ≠ k1100 by decide,
        show k1010 ≠ k0101 by decide, show k0101 ≠ k1010 by decide,
        show k1001 ≠ k0110 by decide, show k0110 ≠ k1001 by decide,
        show k1100 ≠ k1010 by decide, show k1100 ≠ k0101 by decide,
        show k0011 ≠ k1010 by decide, show k0011 ≠ k0101 by decide,
        show k1010 ≠ k1100 by decide, show k0101 ≠ k1100 by decide,
        show k1010 ≠ k0011 by decide, show k0101 ≠ k0011 by decide,
        show k1100 ≠ k1001 by decide, show k1100 ≠ k0110 by decide,
        show k0011 ≠ k1001 by decide, show k0011 ≠ k0110 by decide,
        show k1001 ≠ k1100 by decide, show k0110 ≠ k1100 by decide,
        show k1001 ≠ k0011 by decide, show k0110 ≠ k0011 by decide,
        show k1010 ≠ k1001 by decide, show k1010 ≠ k0110 by decide,
        show k0101 ≠ k1001 by decide, show k0101 ≠ k0110 by decide,
        show k1001 ≠ k1010 by decide, show k0110 ≠ k1010 by decide,
        show k1001 ≠ k0101 by decide, show k0110 ≠ k0101 by decide,
        if_true, if_false]
      ring_nf
      try exact hinv2
  exact ⟨e1, he1_mem, e2, he2_mem, e3, he3_mem, hon,
    hE01_1, hE23_1, hE01_2, hE23_2, hE01_3, hE23_3,
    hE02_1, hE13_1, hE02_2, hE13_2, hE02_3, hE13_3,
    hE03_1, hE12_1, hE03_2, hE12_2, hE03_3, hE12_3⟩

private lemma basis_dfs_4_2 (m2 : ℤ) (hm : LegalM 2 m2) :
    ∃ e1 ∈ dfs 4 2 m2, ∃ e2 ∈ dfs 4 2 m2, ∃ e3 ∈ dfs 4 2 m2, Orthonormal ℂ ![e1, e2, e3] ∧
      Matrix.toEuclideanLin E01 e1 = e1 ∧ Matrix.toEuclideanLin E23 e1 = e1 ∧
      Matrix.toEuclideanLin E01 e2 = -e3 ∧ Matrix.toEuclideanLin E23 e2 = e3 ∧
      Matrix.toEuclideanLin E01 e3 = -e2 ∧ Matrix.toEuclideanLin E23 e3 = e2 ∧
      Matrix.toEuclideanLin E02 e1 = -e3 ∧ Matrix.toEuclideanLin E13 e1 = e3 ∧
      Matrix.toEuclideanLin E02 e2 = e2 ∧ Matrix.toEuclideanLin E13 e2 = e2 ∧
      Matrix.toEuclideanLin E02 e3 = -e1 ∧ Matrix.toEuclideanLin E13 e3 = e1 ∧
      Matrix.toEuclideanLin E03 e1 = -e2 ∧ Matrix.toEuclideanLin E12 e1 = e2 ∧
      Matrix.toEuclideanLin E03 e2 = -e1 ∧ Matrix.toEuclideanLin E12 e2 = e1 ∧
      Matrix.toEuclideanLin E03 e3 = e3 ∧ Matrix.toEuclideanLin E12 e3 = e3 := by
  have hm_cases : m2 = 2 ∨ m2 = 0 ∨ m2 = -2 := by
    rcases hm with ⟨h1, ⟨k, hk⟩⟩
    have hle : -2 ≤ m2 ∧ m2 ≤ 2 := abs_le.mp h1
    omega
  rcases hm_cases with rfl | rfl | rfl
  · exact basis_dfs_4_2_pm 2 (Or.inl rfl)
  · exact basis_dfs_4_2_zero
  · exact basis_dfs_4_2_pm (-2) (Or.inr rfl)

/-! ### Sector-set membership for `J = 1` (`sectorSet 4 2`) and `J = 0` (`sectorSet 4 0`) -/

private lemma spinSector_4_0_eq_dfs : spinSector 4 0 = dfs 4 0 0 := by
  have h := (CollectiveDFS.dfs_finrank 4).2.2.2.2 0 ⟨by omega, by omega⟩
  rw [← h]
  apply le_antisymm
  · refine iSup₂_le fun m2 hm2 => ?_
    have hm0 : m2 = 0 := by rcases hm2 with ⟨h1, _⟩; have := abs_le.mp h1; omega
    subst hm0; exact le_refl _
  · exact le_iSup₂ (f := fun m2 (_ : LegalM 0 m2) => dfs 4 0 m2) 0 ⟨by simp, by simp⟩

private lemma A_vanish_spin0 (ψ : EuclideanSpace ℂ (Qubits 4)) (hψ : ψ ∈ spinSector 4 0) :
    Matrix.toEuclideanLin A1 ψ = 0 ∧
    Matrix.toEuclideanLin A2 ψ = 0 ∧
    Matrix.toEuclideanLin A3 ψ = 0 := by
  rw [spinSector_4_0_eq_dfs] at hψ
  obtain ⟨u0, hu0, v0, hv0, hon, h01u, h23u, h01v, h23v, h02u, h13u, h02v, h13v, h03u, h03v⟩ :=
    basis_dfs_4_0
  have hspan : Submodule.span ℂ (Set.range ![u0, v0]) = dfs 4 0 0 := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    · rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_4_0]
  rw [← hspan] at hψ
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩)
    (fun c x _ hx => ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩) hψ
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨by simp [A1, map_sub, h01u, h23u], by simp [A2, map_sub, h02u, h13u],
      by simp [A3, map_sub, h03u]⟩
  · exact ⟨by simp [A1, map_sub, h01v, h23v], by simp [A2, map_sub, h02v, h13v],
      by simp [A3, map_sub, h03v]⟩

private lemma mem_exchangeLie_four (a b : Fin 4) (hab : a ≠ b) :
    Complex.I • exchange a b ∈ exchangeLie 4 :=
  LieSubalgebra.subset_lieSpan ⟨a, b, hab, rfl⟩

private lemma A_mem_sectorSet_2 :
    A1 ∈ sectorSet 4 2 ∧ A2 ∈ sectorSet 4 2 ∧ A3 ∈ sectorSet 4 2 := by
  have hmake : ∀ (a b c d : Fin 4), a ≠ b → c ≠ d →
      (∀ ψ ∈ spinSector 4 0, Matrix.toEuclideanLin (exchange a b - exchange c d) ψ = 0) →
      (∀ ψ ∈ spinSector 4 4, Matrix.toEuclideanLin (exchange a b - exchange c d) ψ = 0) →
      exchange a b - exchange c d ∈ sectorSet 4 2 := by
    intro a b c d hab hcd hvan0 hvan4
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (exchange a b - exchange c d)ᴴ = exchange a b - exchange c d
      rw [Matrix.conjTranspose_sub, (exchange_isHermitian a b).eq, (exchange_isHermitian c d).eq]
    · rw [smul_sub]
      exact (exchangeLie 4).sub_mem (mem_exchangeLie_four a b hab) (mem_exchangeLie_four c d hcd)
    · intro ψ hψ
      rw [orth_spinSector_4_2] at hψ
      rcases Submodule.mem_sup.mp hψ with ⟨u, hu, v, hv, rfl⟩
      rw [map_add, hvan0 u hu, hvan4 v hv, add_zero]
    · rw [Matrix.trace_sub, trace_exchange_four a b hab, trace_exchange_four c d hcd, sub_self]
  refine ⟨hmake 0 1 2 3 (by decide) (by decide)
      (fun ψ hψ => (A_vanish_spin0 ψ hψ).1)
      (fun ψ hψ => by
        have h := exchanges_fix_spin4 ψ hψ
        rw [map_sub, LinearMap.sub_apply]; exact sub_eq_zero.mpr (h.1.trans h.2.2.2.2.2.symm)),
    hmake 0 2 1 3 (by decide) (by decide)
      (fun ψ hψ => (A_vanish_spin0 ψ hψ).2.1)
      (fun ψ hψ => by
        have h := exchanges_fix_spin4 ψ hψ
        rw [map_sub, LinearMap.sub_apply]; exact sub_eq_zero.mpr (h.2.1.trans h.2.2.2.2.1.symm)),
    hmake 0 3 1 2 (by decide) (by decide)
      (fun ψ hψ => (A_vanish_spin0 ψ hψ).2.2)
      (fun ψ hψ => by
        have h := exchanges_fix_spin4 ψ hψ
        rw [map_sub, LinearMap.sub_apply]; exact sub_eq_zero.mpr (h.2.2.1.trans h.2.2.2.1.symm))⟩

private lemma B1_B2_comm_on_spin2 (ψ : EuclideanSpace ℂ (Qubits 4)) (hψ : ψ ∈ spinSector 4 2) :
    Matrix.toEuclideanLin (hComm B1 B2) ψ = 0 := by
  have hvan_m : ∀ (m2 : ℤ) (hm2 : LegalM 2 m2) (x : EuclideanSpace ℂ (Qubits 4)),
      x ∈ dfs 4 2 m2 → Matrix.toEuclideanLin (hComm B1 B2) x = 0 := by
    intro m2 hm2 x hxm
    obtain ⟨e1, he1, e2, he2, e3, he3, hon,
      h01_1, h23_1, h01_2, h23_2, h01_3, h23_3,
      h02_1, h13_1, h02_2, h13_2, h02_3, h13_3, _⟩ := basis_dfs_4_2 m2 hm2
    have hspan : Submodule.span ℂ (Set.range ![e1, e2, e3]) = dfs 4 2 m2 := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
      · rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_4_2 m2 hm2]
    rw [← hspan] at hxm
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) hxm
    rintro _ ⟨i, rfl⟩
    have hB1_1 : Matrix.toEuclideanLin B1 e1 = (2 : ℂ) • e1 := by
      simp only [B1, map_add, LinearMap.add_apply, h01_1, h23_1]; module
    have hB1_2 : Matrix.toEuclideanLin B1 e2 = 0 := by
      simp only [B1, map_add, LinearMap.add_apply, h01_2, h23_2]; module
    have hB1_3 : Matrix.toEuclideanLin B1 e3 = 0 := by
      simp only [B1, map_add, LinearMap.add_apply, h01_3, h23_3]; module
    have hB2_1 : Matrix.toEuclideanLin B2 e1 = 0 := by
      simp only [B2, map_add, LinearMap.add_apply, h02_1, h13_1]; module
    have hB2_2 : Matrix.toEuclideanLin B2 e2 = (2 : ℂ) • e2 := by
      simp only [B2, map_add, LinearMap.add_apply, h02_2, h13_2]; module
    have hB2_3 : Matrix.toEuclideanLin B2 e3 = 0 := by
      simp only [B2, map_add, LinearMap.add_apply, h02_3, h13_3]; module
    have h0e : (![e1, e2, e3] : Fin 3 → EuclideanSpace ℂ (Qubits 4)) ⟨0, by decide⟩ = e1 := rfl
    have h1e : (![e1, e2, e3] : Fin 3 → EuclideanSpace ℂ (Qubits 4)) ⟨1, by decide⟩ = e2 := rfl
    have h2e : (![e1, e2, e3] : Fin 3 → EuclideanSpace ℂ (Qubits 4)) ⟨2, by decide⟩ = e3 := rfl
    fin_cases i
    · simp only [h0e, hComm, map_smul, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, toEuclideanLin_mul_apply, hB1_1, hB2_1, map_zero, map_smul,
        sub_self, smul_zero]
    · simp only [h1e, hComm, map_smul, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, toEuclideanLin_mul_apply, hB1_2, hB2_2, map_zero, map_smul,
        sub_self, smul_zero]
    · simp only [h2e, hComm, map_smul, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, toEuclideanLin_mul_apply, hB1_3, hB2_3, map_zero,
        sub_self, smul_zero]
  have hspin2 : spinSector 4 2 ≤ dfs 4 2 (-2) ⊔ dfs 4 2 0 ⊔ dfs 4 2 2 := by
    rw [← (CollectiveDFS.dfs_finrank 4).2.2.2.2 2 ⟨by omega, by omega⟩]
    refine iSup₂_le fun m2 hm2 => ?_
    have hm_cases : m2 = -2 ∨ m2 = 0 ∨ m2 = 2 := by
      rcases hm2 with ⟨h1, ⟨k, hk⟩⟩; have := abs_le.mp h1; omega
    rcases hm_cases with rfl | rfl | rfl
    · exact le_trans le_sup_left le_sup_left
    · exact le_trans le_sup_right le_sup_left
    · exact le_sup_right
  rcases Submodule.mem_sup.mp (hspin2 hψ) with ⟨u, hu, z, hz, rfl⟩
  rcases Submodule.mem_sup.mp hu with ⟨x, hx, y, hy, rfl⟩
  have h1 := hvan_m (-2) ⟨by norm_num, ⟨2, by ring⟩⟩ x hx
  have h2 := hvan_m 0 ⟨by norm_num, ⟨1, by ring⟩⟩ y hy
  have h3 := hvan_m 2 ⟨by norm_num, ⟨0, by ring⟩⟩ z hz
  simp [h1, h2, h3]

private noncomputable def Y0 : Matrix (Qubits 4) (Qubits 4) ℂ :=
  ((4 * (Real.sqrt 3 : ℂ))⁻¹) • hComm B1 B2

private noncomputable def X0 : Matrix (Qubits 4) (Qubits 4) ℂ :=
  (-(1 / 4 : ℂ)) • hComm Y0 B1

private noncomputable def Z0 : Matrix (Qubits 4) (Qubits 4) ℂ :=
  (1 / 2 : ℂ) • hComm X0 Y0

private lemma Y0_X0_Z0_mem_sectorSet_0 :
    Y0 ∈ sectorSet 4 0 ∧ X0 ∈ sectorSet 4 0 ∧ Z0 ∈ sectorSet 4 0 := by
  have hB1_H : B1.IsHermitian := by
    change (E01 + E23)ᴴ = E01 + E23
    rw [Matrix.conjTranspose_add, E01, E23, (exchange_isHermitian _ _).eq, (exchange_isHermitian _ _).eq]
  have hB2_H : B2.IsHermitian := by
    change (E02 + E13)ᴴ = E02 + E13
    rw [Matrix.conjTranspose_add, E02, E13, (exchange_isHermitian _ _).eq, (exchange_isHermitian _ _).eq]
  have hB1_lie : Complex.I • B1 ∈ exchangeLie 4 := by
    rw [B1, smul_add]
    exact (exchangeLie 4).add_mem (mem_exchangeLie_four 0 1 (by decide))
      (mem_exchangeLie_four 2 3 (by decide))
  have hB2_lie : Complex.I • B2 ∈ exchangeLie 4 := by
    rw [B2, smul_add]
    exact (exchangeLie 4).add_mem (mem_exchangeLie_four 0 2 (by decide))
      (mem_exchangeLie_four 1 3 (by decide))
  have hB1_comm_C4 : Commute B1 (partialCasimir 4 4) := by
    have hc := (CollectiveDFS.exchange_commute_collective 4).2.1
    exact Commute.add_left (hc 0 1 (by decide)) (hc 2 3 (by decide))
  have hB1_maps_orth : ∀ ψ ∈ (spinSector 4 0)ᗮ, Matrix.toEuclideanLin B1 ψ ∈ (spinSector 4 0)ᗮ := by
    intro ψ hψ
    rw [orth_spinSector_4_0] at hψ ⊢
    rcases Submodule.mem_sup.mp hψ with ⟨u, hu, v, hv, rfl⟩
    rw [map_add]
    refine Submodule.add_mem_sup ?_ ?_
    · simp only [spinSector, casimirEigenspace, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
        map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero] at hu ⊢
      rw [← toEuclideanLin_mul_apply, ← hB1_comm_C4.eq, toEuclideanLin_mul_apply, hu, map_smul]
    · simp only [spinSector, casimirEigenspace, LinearMap.mem_ker, map_sub, LinearMap.sub_apply,
        map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero] at hv ⊢
      rw [← toEuclideanLin_mul_apply, ← hB1_comm_C4.eq, toEuclideanLin_mul_apply, hv, map_smul]
  have hY0_raw : hComm B1 B2 ∈ sectorSet 4 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (Complex.I • (B1 * B2 - B2 * B1))ᴴ = Complex.I • (B1 * B2 - B2 * B1)
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hB1_H.eq, hB2_H.eq, Complex.star_def, Complex.conj_I,
        neg_smul, ← smul_neg, neg_sub]
    · have heq : Complex.I • hComm B1 B2 = ⁅Complex.I • B1, Complex.I • B2⁆ := by
        change Complex.I • (Complex.I • (B1 * B2 - B2 * B1)) =
          (Complex.I • B1) * (Complex.I • B2) - (Complex.I • B2) * (Complex.I • B1)
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact (exchangeLie 4).lie_mem hB1_lie hB2_lie
    · intro ψ hψ
      rw [orth_spinSector_4_0] at hψ
      rcases Submodule.mem_sup.mp hψ with ⟨u, hu, v, hv, rfl⟩
      rw [map_add, B1_B2_comm_on_spin2 u hu, zero_add]
      have hfix := exchanges_fix_spin4 v hv
      have hB1v : Matrix.toEuclideanLin B1 v = (2 : ℂ) • v := by
        simp only [B1, map_add, LinearMap.add_apply, hfix.1, hfix.2.2.2.2.2]; module
      have hB2v : Matrix.toEuclideanLin B2 v = (2 : ℂ) • v := by
        simp only [B2, map_add, LinearMap.add_apply, hfix.2.1, hfix.2.2.2.2.1]; module
      simp only [hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        toEuclideanLin_mul_apply, hB1v, hB2v, map_smul, sub_self, smul_zero]
    · rw [hComm, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
  have hY0 : Y0 ∈ sectorSet 4 0 := by
    have hc : ((4 * (Real.sqrt 3 : ℂ))⁻¹) = (((4 * Real.sqrt 3)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [Y0, hc]
    exact sectorSet_smul_real _ hY0_raw
  have hX0_raw : hComm Y0 B1 ∈ sectorSet 4 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (Complex.I • (Y0 * B1 - B1 * Y0))ᴴ = Complex.I • (Y0 * B1 - B1 * Y0)
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hY0.1.eq, hB1_H.eq, Complex.star_def, Complex.conj_I,
        neg_smul, ← smul_neg, neg_sub]
    · have heq : Complex.I • hComm Y0 B1 = ⁅Complex.I • Y0, Complex.I • B1⁆ := by
        change Complex.I • (Complex.I • (Y0 * B1 - B1 * Y0)) =
          (Complex.I • Y0) * (Complex.I • B1) - (Complex.I • B1) * (Complex.I • Y0)
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
        ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact (exchangeLie 4).lie_mem hY0.2.1 hB1_lie
    · intro ψ hψ
      simp only [hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        toEuclideanLin_mul_apply, hY0.2.2.1 ψ hψ, hY0.2.2.1 _ (hB1_maps_orth ψ hψ),
        map_zero, sub_self, smul_zero]
    · rw [hComm, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
  have hX0 : X0 ∈ sectorSet 4 0 := by
    have hc : (-(1 / 4 : ℂ)) = Complex.ofReal (-(1 / 4 : ℝ)) := by push_cast; rfl
    rw [X0, hc]
    exact sectorSet_smul_real (-(1 / 4 : ℝ)) hX0_raw
  have hZ0 : Z0 ∈ sectorSet 4 0 := by
    have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Z0, hc]
    exact sectorSet_smul_real _ (sectorSet_hComm hX0 hY0)
  exact ⟨hY0, hX0, hZ0⟩

/-! ### Sector universality for `n = 4` -/

private lemma reachesSu_4_0 : ReachesSu 4 0 0 := by
  obtain ⟨u0, hu0, v0, hv0, hon, h01u, h23u, h01v, h23v, h02u, h13u, h02v, h13v, _⟩ := basis_dfs_4_0
  obtain ⟨hY0, hX0, hZ0⟩ := Y0_X0_Z0_mem_sectorSet_0
  have hspan : Submodule.span ℂ (Set.range ![u0, v0]) = dfs 4 0 0 := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    · rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_4_0]
  have hB1u : Matrix.toEuclideanLin B1 u0 = (-2 : ℂ) • u0 := by
    simp only [B1, map_add, LinearMap.add_apply, h01u, h23u]; module
  have hB1v : Matrix.toEuclideanLin B1 v0 = (2 : ℂ) • v0 := by
    simp only [B1, map_add, LinearMap.add_apply, h01v, h23v]; module
  have hB2u : Matrix.toEuclideanLin B2 u0 = u0 - (Real.sqrt 3 : ℂ) • v0 := by
    simp only [B2, map_add, LinearMap.add_apply, h02u, h13u]; module
  have hB2v : Matrix.toEuclideanLin B2 v0 = -(Real.sqrt 3 : ℂ) • u0 - v0 := by
    simp only [B2, map_add, LinearMap.add_apply, h02v, h13v]; module
  have hs3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  have hY0u : Matrix.toEuclideanLin Y0 u0 = (-Complex.I) • v0 := by
    simp only [Y0, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hB1u, hB2u, hB1v, hB2v, map_sub, map_smul]
    have hcoef : (4 * (Real.sqrt 3 : ℂ))⁻¹ * Complex.I * (-4 * (Real.sqrt 3 : ℂ)) = -Complex.I := by
      field_simp [hs3_ne]
    calc
      (4 * (Real.sqrt 3 : ℂ))⁻¹ • Complex.I •
          ((-2 : ℂ) • u0 - (Real.sqrt 3 : ℂ) • (2 : ℂ) • v0 - (-2 : ℂ) • (u0 - (Real.sqrt 3 : ℂ) • v0))
          = ((4 * (Real.sqrt 3 : ℂ))⁻¹ * Complex.I * (-4 * (Real.sqrt 3 : ℂ))) • v0 := by module
      _ = (-Complex.I) • v0 := by rw [hcoef]
  have hY0v : Matrix.toEuclideanLin Y0 v0 = Complex.I • u0 := by
    simp only [Y0, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hB1u, hB1v, hB2v]
    have hcoef : (4 * (Real.sqrt 3 : ℂ))⁻¹ * Complex.I * (4 * (Real.sqrt 3 : ℂ)) = Complex.I := by
      field_simp [hs3_ne]
    calc
      (4 * (Real.sqrt 3 : ℂ))⁻¹ • Complex.I •
          ((-(Real.sqrt 3 : ℂ)) • (-2 : ℂ) • u0 - (2 : ℂ) • v0 -
            (2 : ℂ) • (-(Real.sqrt 3 : ℂ) • u0 - v0))
          = ((4 * (Real.sqrt 3 : ℂ))⁻¹ * Complex.I * (4 * (Real.sqrt 3 : ℂ))) • u0 := by module
      _ = Complex.I • u0 := by rw [hcoef]
  have hX0u : Matrix.toEuclideanLin X0 u0 = v0 := by
    simp only [X0, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hB1u, hY0u, hB1v, map_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (-(1 / 4 : ℂ)) • Complex.I • ((-2 : ℂ) • (-Complex.I) • v0 - (-Complex.I) • (2 : ℂ) • v0)
          = (-(1 / 4 : ℂ) * (Complex.I * Complex.I) * 4) • v0 := by module
      _ = v0 := by rw [hI2]; norm_num
  have hX0v : Matrix.toEuclideanLin X0 v0 = u0 := by
    simp only [X0, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hB1v, hY0v, hB1u, map_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (-(1 / 4 : ℂ)) • Complex.I • ((2 : ℂ) • Complex.I • u0 - Complex.I • (-2 : ℂ) • u0)
          = (-(1 / 4 : ℂ) * (Complex.I * Complex.I) * 4) • u0 := by module
      _ = u0 := by rw [hI2]; norm_num
  have hZ0u : Matrix.toEuclideanLin Z0 u0 = u0 := by
    simp only [Z0, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX0u, hY0u, hX0v, hY0v, map_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (1 / 2 : ℂ) • Complex.I • ((-Complex.I) • u0 - Complex.I • u0)
          = ((1 / 2 : ℂ) * (Complex.I * Complex.I) * (-2)) • u0 := by module
      _ = u0 := by rw [hI2]; norm_num
  have hZ0v : Matrix.toEuclideanLin Z0 v0 = -v0 := by
    simp only [Z0, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX0u, hY0u, hX0v, hY0v, map_smul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (1 / 2 : ℂ) • Complex.I • (Complex.I • v0 - (-Complex.I) • v0)
          = ((1 / 2 : ℂ) * (Complex.I * Complex.I) * 2) • v0 := by module
      _ = -v0 := by rw [hI2]; norm_num
  intro A hA
  have htr := trace_eq_sum_of_isSuOn (dfs 4 0 0) ![u0, v0] hon hspan A hA
  rw [hA.2.2.2, Fin.sum_univ_two] at htr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at htr
  have hAu_re : inner ℂ u0 (Matrix.toEuclideanLin A u0) =
      ((inner ℂ u0 (Matrix.toEuclideanLin A u0)).re : ℂ) := by
    have hsymm : inner ℂ u0 (Matrix.toEuclideanLin A u0) =
        starRingEnd ℂ (inner ℂ u0 (Matrix.toEuclideanLin A u0)) := by
      rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.1.eq]
    apply Complex.ext
    · simp
    · have := congrArg Complex.im hsymm; simp only [Complex.conj_im] at this; simp only [Complex.ofReal_im]; linarith
  have hAv_eq : inner ℂ v0 (Matrix.toEuclideanLin A v0) =
      -((inner ℂ u0 (Matrix.toEuclideanLin A u0)).re : ℂ) := by
    rw [← hAu_re]; exact eq_neg_of_add_eq_zero_right htr.symm
  have hAuv : inner ℂ u0 (Matrix.toEuclideanLin A v0) =
      starRingEnd ℂ (inner ℂ v0 (Matrix.toEuclideanLin A u0)) := by
    rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.1.eq]
  let a : ℝ := (inner ℂ u0 (Matrix.toEuclideanLin A u0)).re
  let b : ℝ := (inner ℂ v0 (Matrix.toEuclideanLin A u0)).re
  let c : ℝ := (inner ℂ v0 (Matrix.toEuclideanLin A u0)).im
  let X : Matrix (Qubits 4) (Qubits 4) ℂ := (a : ℂ) • Z0 + (b : ℂ) • X0 + ((-c : ℝ) : ℂ) • Y0
  have hX_mem : X ∈ sectorSet 4 0 :=
    sectorSet_add (sectorSet_add (sectorSet_smul_real a hZ0) (sectorSet_smul_real b hX0))
      (sectorSet_smul_real (-c) hY0)
  have hdecomp : ∀ ψ ∈ dfs 4 0 0, ψ = inner ℂ u0 ψ • u0 + inner ℂ v0 ψ • v0 := by
    intro ψ hψ
    rw [← hspan] at hψ
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
      rw [inner_add_right, inner_add_right, add_smul, add_smul]
      calc x + y = (inner ℂ u0 x • u0 + inner ℂ v0 x • v0) + (inner ℂ u0 y • u0 + inner ℂ v0 y • v0) := by
            rw [← hx, ← hy]
        _ = (inner ℂ u0 x • u0 + inner ℂ u0 y • u0) + (inner ℂ v0 x • v0 + inner ℂ v0 y • v0) := by abel)
      (fun r x _ hx => by
        rw [inner_smul_right, inner_smul_right]
        calc r • x = r • (inner ℂ u0 x • u0 + inner ℂ v0 x • v0) := by rw [← hx]
          _ = (r * inner ℂ u0 x) • u0 + (r * inner ℂ v0 x) • v0 := by module) hψ
    rintro _ ⟨i, rfl⟩
    have hun : ‖u0‖ = 1 := by simpa using hon.1 0
    have huv : inner ℂ u0 v0 = 0 := by simpa using (orthonormal_iff_ite.mp hon) 0 1
    have hvu : inner ℂ v0 u0 = 0 := by simpa using (orthonormal_iff_ite.mp hon) 1 0
    have hvn : ‖v0‖ = 1 := by simpa using hon.1 1
    fin_cases i
    · simp [hun, hvu]
    · simp [hvn, huv]
  have hXu_eq : Matrix.toEuclideanLin X u0 = Matrix.toEuclideanLin A u0 := by
    rw [hdecomp _ (hA.2.1 u0 hu0)]
    simp only [X, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hZ0u, hX0u, hY0u, smul_smul]
    have h1 : (a : ℂ) = inner ℂ u0 (Matrix.toEuclideanLin A u0) := hAu_re.symm
    have h2 : (b : ℂ) + (-c : ℂ) * -Complex.I = inner ℂ v0 (Matrix.toEuclideanLin A u0) := by
      apply Complex.ext <;> simp [b, c]
    rw [← h1, ← h2]; module
  have hXv_eq : Matrix.toEuclideanLin X v0 = Matrix.toEuclideanLin A v0 := by
    rw [hdecomp _ (hA.2.1 v0 hv0)]
    simp only [X, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hZ0v, hX0v, hY0v, smul_smul]
    have h1 : (-a : ℂ) = inner ℂ v0 (Matrix.toEuclideanLin A v0) := by simpa [a] using hAv_eq.symm
    have h2 : (b : ℂ) + (-c : ℂ) * Complex.I = inner ℂ u0 (Matrix.toEuclideanLin A v0) := by
      rw [hAuv, Complex.ext_iff]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
      constructor <;> simp [b, c]
    rw [← h1, ← h2]; module
  refine ⟨X, hX_mem, fun ψ hψ => ?_⟩
  rw [hdecomp ψ hψ]
  simp only [LinearMap.map_add, LinearMap.map_smul, hXu_eq, hXv_eq]

private lemma reachesSu_4_2 (m2 : ℤ) (hm : LegalM 2 m2) : ReachesSu 4 2 m2 := by
  obtain ⟨e1, he1, e2, he2, e3, he3, hon,
    h01_1, h23_1, h01_2, h23_2, h01_3, h23_3,
    h02_1, h13_1, h02_2, h13_2, h02_3, h13_3,
    h03_1, h12_1, h03_2, h12_2, h03_3, h12_3⟩ := basis_dfs_4_2 m2 hm
  obtain ⟨hA1, hA2, hA3⟩ := A_mem_sectorSet_2
  have hspan : Submodule.span ℂ (Set.range ![e1, e2, e3]) = dfs 4 2 m2 := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
    · rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin, finrank_4_2 m2 hm]
  let X23 : Matrix (Qubits 4) (Qubits 4) ℂ := (((-(1 / 2 : ℝ)) : ℝ) : ℂ) • A1
  let X13 : Matrix (Qubits 4) (Qubits 4) ℂ := (((-(1 / 2 : ℝ)) : ℝ) : ℂ) • A2
  let X12 : Matrix (Qubits 4) (Qubits 4) ℂ := (((-(1 / 2 : ℝ)) : ℝ) : ℂ) • A3
  let Y23 : Matrix (Qubits 4) (Qubits 4) ℂ := hComm X12 X13
  let Y13 : Matrix (Qubits 4) (Qubits 4) ℂ := hComm X12 X23
  let Y12 : Matrix (Qubits 4) (Qubits 4) ℂ := hComm X13 X23
  let Z13 : Matrix (Qubits 4) (Qubits 4) ℂ := ((1 / 2 : ℝ) : ℂ) • hComm X13 Y13
  let Z23 : Matrix (Qubits 4) (Qubits 4) ℂ := ((1 / 2 : ℝ) : ℂ) • hComm X23 Y23
  have hX23 : X23 ∈ sectorSet 4 2 := sectorSet_smul_real (-(1 / 2 : ℝ)) hA1
  have hX13 : X13 ∈ sectorSet 4 2 := sectorSet_smul_real (-(1 / 2 : ℝ)) hA2
  have hX12 : X12 ∈ sectorSet 4 2 := sectorSet_smul_real (-(1 / 2 : ℝ)) hA3
  have hY23 : Y23 ∈ sectorSet 4 2 := sectorSet_hComm hX12 hX13
  have hY13 : Y13 ∈ sectorSet 4 2 := sectorSet_hComm hX12 hX23
  have hY12 : Y12 ∈ sectorSet 4 2 := sectorSet_hComm hX13 hX23
  have hZ13 : Z13 ∈ sectorSet 4 2 := sectorSet_smul_real _ (sectorSet_hComm hX13 hY13)
  have hZ23 : Z23 ∈ sectorSet 4 2 := sectorSet_smul_real _ (sectorSet_hComm hX23 hY23)
  have hX23_1 : Matrix.toEuclideanLin X23 e1 = 0 := by
    simp only [X23, A1, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h01_1, h23_1]; module
  have hX23_2 : Matrix.toEuclideanLin X23 e2 = e3 := by
    simp only [X23, A1, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h01_2, h23_2]; push_cast; module
  have hX23_3 : Matrix.toEuclideanLin X23 e3 = e2 := by
    simp only [X23, A1, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h01_3, h23_3]; push_cast; module
  have hX13_1 : Matrix.toEuclideanLin X13 e1 = e3 := by
    simp only [X13, A2, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h02_1, h13_1]; push_cast; module
  have hX13_2 : Matrix.toEuclideanLin X13 e2 = 0 := by
    simp only [X13, A2, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h02_2, h13_2]; module
  have hX13_3 : Matrix.toEuclideanLin X13 e3 = e1 := by
    simp only [X13, A2, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h02_3, h13_3]; push_cast; module
  have hX12_1 : Matrix.toEuclideanLin X12 e1 = e2 := by
    simp only [X12, A3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h03_1, h12_1]; push_cast; module
  have hX12_2 : Matrix.toEuclideanLin X12 e2 = e1 := by
    simp only [X12, A3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h03_2, h12_2]; push_cast; module
  have hX12_3 : Matrix.toEuclideanLin X12 e3 = 0 := by
    simp only [X12, A3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, h03_3, h12_3]; module
  have hY23_1 : Matrix.toEuclideanLin Y23 e1 = 0 := by
    simp only [Y23, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX12_1, hX13_1, hX12_3, hX13_2, sub_self, smul_zero]
  have hY23_2 : Matrix.toEuclideanLin Y23 e2 = (-Complex.I) • e3 := by
    simp only [Y23, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX12_2, hX13_2, hX13_1, map_zero]; module
  have hY23_3 : Matrix.toEuclideanLin Y23 e3 = Complex.I • e2 := by
    simp only [Y23, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX12_3, hX13_3, hX12_1, map_zero]; module
  have hY13_1 : Matrix.toEuclideanLin Y13 e1 = (-Complex.I) • e3 := by
    simp only [Y13, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX12_1, hX23_1, hX23_2, map_zero]; module
  have hY13_2 : Matrix.toEuclideanLin Y13 e2 = 0 := by
    simp only [Y13, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX12_2, hX23_2, hX12_3, hX23_1, sub_self, smul_zero]
  have hY13_3 : Matrix.toEuclideanLin Y13 e3 = Complex.I • e1 := by
    simp only [Y13, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX12_3, hX23_3, hX12_2, map_zero]; module
  have hY12_1 : Matrix.toEuclideanLin Y12 e1 = (-Complex.I) • e2 := by
    simp only [Y12, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX13_1, hX23_1, hX23_3, map_zero]; module
  have hY12_2 : Matrix.toEuclideanLin Y12 e2 = Complex.I • e1 := by
    simp only [Y12, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX13_2, hX23_2, hX13_3, map_zero]; module
  have hY12_3 : Matrix.toEuclideanLin Y12 e3 = 0 := by
    simp only [Y12, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX13_3, hX23_3, hX13_2, hX23_1, sub_self, smul_zero]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hZ13_1 : Matrix.toEuclideanLin Z13 e1 = e1 := by
    simp only [Z13, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX13_1, hY13_1, hX13_3, hY13_3, map_smul]
    calc (((1 / 2 : ℝ) : ℂ) • Complex.I • ((-Complex.I) • e1 - Complex.I • e1))
        = ((1 / 2 : ℂ) * (Complex.I * Complex.I) * (-2)) • e1 := by push_cast; module
      _ = e1 := by rw [hI2]; norm_num
  have hZ13_2 : Matrix.toEuclideanLin Z13 e2 = 0 := by
    simp only [Z13, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX13_2, hY13_2, map_zero, sub_self, smul_zero]
  have hZ13_3 : Matrix.toEuclideanLin Z13 e3 = -e3 := by
    simp only [Z13, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX13_3, hY13_3, hX13_1, hY13_1, map_smul]
    calc (((1 / 2 : ℝ) : ℂ) • Complex.I • (Complex.I • e3 - (-Complex.I) • e3))
        = ((1 / 2 : ℂ) * (Complex.I * Complex.I) * 2) • e3 := by push_cast; module
      _ = -e3 := by rw [hI2]; norm_num
  have hZ23_1 : Matrix.toEuclideanLin Z23 e1 = 0 := by
    simp only [Z23, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX23_1, hY23_1, map_zero, sub_self, smul_zero]
  have hZ23_2 : Matrix.toEuclideanLin Z23 e2 = e2 := by
    simp only [Z23, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX23_2, hY23_2, hX23_3, hY23_3, map_smul]
    calc (((1 / 2 : ℝ) : ℂ) • Complex.I • ((-Complex.I) • e2 - Complex.I • e2))
        = ((1 / 2 : ℂ) * (Complex.I * Complex.I) * (-2)) • e2 := by push_cast; module
      _ = e2 := by rw [hI2]; norm_num
  have hZ23_3 : Matrix.toEuclideanLin Z23 e3 = -e3 := by
    simp only [Z23, hComm, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hX23_3, hY23_3, hX23_2, hY23_2, map_smul]
    calc (((1 / 2 : ℝ) : ℂ) • Complex.I • (Complex.I • e3 - (-Complex.I) • e3))
        = ((1 / 2 : ℂ) * (Complex.I * Complex.I) * 2) • e3 := by push_cast; module
      _ = -e3 := by rw [hI2]; norm_num
  intro A hA
  have htr := trace_eq_sum_of_isSuOn (dfs 4 2 m2) ![e1, e2, e3] hon hspan A hA
  rw [hA.2.2.2, Fin.sum_univ_three] at htr
  change 0 = inner ℂ e1 (Matrix.toEuclideanLin A e1) + inner ℂ e2 (Matrix.toEuclideanLin A e2) +
    inner ℂ e3 (Matrix.toEuclideanLin A e3) at htr
  have hdiag_re : ∀ w : EuclideanSpace ℂ (Qubits 4),
      inner ℂ w (Matrix.toEuclideanLin A w) = ((inner ℂ w (Matrix.toEuclideanLin A w)).re : ℂ) := by
    intro w
    have hsymm : inner ℂ w (Matrix.toEuclideanLin A w) =
        starRingEnd ℂ (inner ℂ w (Matrix.toEuclideanLin A w)) := by
      rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.1.eq]
    apply Complex.ext
    · simp
    · have := congrArg Complex.im hsymm; simp only [Complex.conj_im] at this; simp only [Complex.ofReal_im]; linarith
  have hoff_conj : ∀ w z : EuclideanSpace ℂ (Qubits 4),
      inner ℂ w (Matrix.toEuclideanLin A z) = starRingEnd ℂ (inner ℂ z (Matrix.toEuclideanLin A w)) := by
    intro w z
    rw [inner_conj_symm, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.1.eq]
  let d1 : ℝ := (inner ℂ e1 (Matrix.toEuclideanLin A e1)).re
  let d2 : ℝ := (inner ℂ e2 (Matrix.toEuclideanLin A e2)).re
  let r12 : ℝ := (inner ℂ e2 (Matrix.toEuclideanLin A e1)).re
  let i12 : ℝ := (inner ℂ e2 (Matrix.toEuclideanLin A e1)).im
  let r13 : ℝ := (inner ℂ e3 (Matrix.toEuclideanLin A e1)).re
  let i13 : ℝ := (inner ℂ e3 (Matrix.toEuclideanLin A e1)).im
  let r23 : ℝ := (inner ℂ e3 (Matrix.toEuclideanLin A e2)).re
  let i23 : ℝ := (inner ℂ e3 (Matrix.toEuclideanLin A e2)).im
  let X : Matrix (Qubits 4) (Qubits 4) ℂ :=
    (d1 : ℂ) • Z13 + (d2 : ℂ) • Z23 +
    (r12 : ℂ) • X12 + ((-i12 : ℝ) : ℂ) • Y12 +
    (r13 : ℂ) • X13 + ((-i13 : ℝ) : ℂ) • Y13 +
    (r23 : ℂ) • X23 + ((-i23 : ℝ) : ℂ) • Y23
  have hX_mem : X ∈ sectorSet 4 2 :=
    sectorSet_add (sectorSet_add (sectorSet_add (sectorSet_add
      (sectorSet_add (sectorSet_add (sectorSet_add
        (sectorSet_smul_real d1 hZ13) (sectorSet_smul_real d2 hZ23))
        (sectorSet_smul_real r12 hX12)) (sectorSet_smul_real (-i12) hY12))
        (sectorSet_smul_real r13 hX13)) (sectorSet_smul_real (-i13) hY13))
        (sectorSet_smul_real r23 hX23)) (sectorSet_smul_real (-i23) hY23)
  have hdecomp : ∀ ψ ∈ dfs 4 2 m2,
      ψ = inner ℂ e1 ψ • e1 + inner ℂ e2 ψ • e2 + inner ℂ e3 ψ • e3 := by
    intro ψ hψ
    rw [← hspan] at hψ
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by
      simp only [inner_add_right, add_smul]
      calc x + y = (inner ℂ e1 x • e1 + inner ℂ e2 x • e2 + inner ℂ e3 x • e3) +
            (inner ℂ e1 y • e1 + inner ℂ e2 y • e2 + inner ℂ e3 y • e3) := by rw [← hx, ← hy]
        _ = (inner ℂ e1 x • e1 + inner ℂ e1 y • e1) +
            (inner ℂ e2 x • e2 + inner ℂ e2 y • e2) +
            (inner ℂ e3 x • e3 + inner ℂ e3 y • e3) := by abel)
      (fun r x _ hx => by
        simp only [inner_smul_right]
        calc r • x = r • (inner ℂ e1 x • e1 + inner ℂ e2 x • e2 + inner ℂ e3 x • e3) := by rw [← hx]
          _ = (r * inner ℂ e1 x) • e1 + (r * inner ℂ e2 x) • e2 + (r * inner ℂ e3 x) • e3 := by module) hψ
    rintro _ ⟨i, rfl⟩
    have hn1 : ‖e1‖ = 1 := by simpa using hon.1 0
    have h12 : inner ℂ e1 e2 = 0 := by simpa using (orthonormal_iff_ite.mp hon) 0 1
    have h13 : inner ℂ e1 e3 = 0 := by simpa using (orthonormal_iff_ite.mp hon) 0 2
    have h21 : inner ℂ e2 e1 = 0 := by simpa using (orthonormal_iff_ite.mp hon) 1 0
    have hn2 : ‖e2‖ = 1 := by simpa using hon.1 1
    have h23 : inner ℂ e2 e3 = 0 := by simpa using (orthonormal_iff_ite.mp hon) 1 2
    have h31 : inner ℂ e3 e1 = 0 := by simpa using (orthonormal_iff_ite.mp hon) 2 0
    have h32 : inner ℂ e3 e2 = 0 := by simpa using (orthonormal_iff_ite.mp hon) 2 1
    have hn3 : ‖e3‖ = 1 := by simpa using hon.1 2
    fin_cases i
    · simp [hn1, h21, h31]
    · simp [h12, hn2, h32]
    · simp [h13, h23, hn3]
  have hd3 : inner ℂ e3 (Matrix.toEuclideanLin A e3) = -((d1 : ℂ) + (d2 : ℂ)) := by
    have h1 : (d1 : ℂ) = inner ℂ e1 (Matrix.toEuclideanLin A e1) := (hdiag_re e1).symm
    have h2 : (d2 : ℂ) = inner ℂ e2 (Matrix.toEuclideanLin A e2) := (hdiag_re e2).symm
    rw [h1, h2]
    linear_combination -htr
  have hmk_pos : ∀ z : ℂ, ((z.re : ℂ) + (-(z.im) : ℂ) * (-Complex.I)) = z := fun z => by
    apply Complex.ext <;> simp
  have hmk_conj : ∀ z : ℂ, ((z.re : ℂ) + (-(z.im) : ℂ) * Complex.I) = starRingEnd ℂ z := fun z => by
    rw [Complex.ext_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    constructor <;> simp
  have hXe1 : Matrix.toEuclideanLin X e1 = Matrix.toEuclideanLin A e1 := by
    rw [hdecomp _ (hA.2.1 e1 he1)]
    simp only [X, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hZ13_1, hZ23_1, hX12_1, hY12_1, hX13_1, hY13_1, hX23_1, hY23_1, smul_zero, smul_smul]
    rw [hdiag_re e1, ← hmk_pos (inner ℂ e2 (Matrix.toEuclideanLin A e1)),
      ← hmk_pos (inner ℂ e3 (Matrix.toEuclideanLin A e1))]
    dsimp only [d1, r12, i12, r13, i13]; module
  have hXe2 : Matrix.toEuclideanLin X e2 = Matrix.toEuclideanLin A e2 := by
    rw [hdecomp _ (hA.2.1 e2 he2)]
    simp only [X, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hZ13_2, hZ23_2, hX12_2, hY12_2, hX13_2, hY13_2, hX23_2, hY23_2, smul_zero, smul_smul]
    rw [hdiag_re e2, hoff_conj e1 e2, ← hmk_conj (inner ℂ e2 (Matrix.toEuclideanLin A e1)),
      ← hmk_pos (inner ℂ e3 (Matrix.toEuclideanLin A e2))]
    dsimp only [d2, r12, i12, r23, i23]; module
  have hXe3 : Matrix.toEuclideanLin X e3 = Matrix.toEuclideanLin A e3 := by
    rw [hdecomp _ (hA.2.1 e3 he3)]
    simp only [X, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hZ13_3, hZ23_3, hX12_3, hY12_3, hX13_3, hY13_3, hX23_3, hY23_3, smul_zero, smul_smul]
    rw [hd3, hoff_conj e1 e3, hoff_conj e2 e3,
      ← hmk_conj (inner ℂ e3 (Matrix.toEuclideanLin A e1)),
      ← hmk_conj (inner ℂ e3 (Matrix.toEuclideanLin A e2))]
    dsimp only [d1, d2, r13, i13, r23, i23]; module
  refine ⟨X, hX_mem, fun ψ hψ => ?_⟩
  rw [hdecomp ψ hψ]
  simp only [LinearMap.map_add, LinearMap.map_smul, hXe1, hXe2, hXe3]

private lemma sectorUniversal_four : SectorUniversal 4 := by
  intro j2 hj2 m2 hm2
  have hj_cases : j2 = 0 ∨ j2 = 2 ∨ j2 = 4 := by rcases hj2 with ⟨h1, h2⟩; omega
  rcases hj_cases with rfl | rfl | rfl
  · have hm0 : m2 = 0 := by rcases hm2 with ⟨h1, _⟩; have := abs_le.mp h1; omega
    subst hm0; exact reachesSu_4_0
  · exact reachesSu_4_2 m2 hm2
  · intro A hA
    refine ⟨0, sectorSet_zero 4 4, fun ψ hψ => ?_⟩
    rw [isSuOn_eq_zero_of_finrank_eq_one (dfs 4 4 m2) (finrank_4_4 m2 hm2) A hA ψ hψ,
      map_zero, LinearMap.zero_apply]

end BaseFourAux

theorem solution :
    (∀ m2 : ℤ, LegalM 4 m2 → Module.finrank ℂ (dfs 4 4 m2) = 1) ∧
    (∀ m2 : ℤ, LegalM 2 m2 → Module.finrank ℂ (dfs 4 2 m2) = 3) ∧
    Module.finrank ℂ (dfs 4 0 0) = 2 ∧
    SectorUniversal 4 :=
  ⟨BaseFourAux.finrank_4_4, BaseFourAux.finrank_4_2, BaseFourAux.finrank_4_0,
    BaseFourAux.sectorUniversal_four⟩
