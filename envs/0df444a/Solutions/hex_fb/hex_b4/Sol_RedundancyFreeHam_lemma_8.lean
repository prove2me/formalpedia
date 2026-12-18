-- Prove2me | solution 1 for RedundancyFreeHam.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:24:53.19982+00:00
-- url     : https://prove2.me/submissions/9b274405-7038-4e25-8cfa-df617b3930a7

import Mathlib
import Definitions.hex_76.hex_51.Def_RedundancyFreeHam_Gadget

open Matrix
open scoped Kronecker ComplexOrder

open RedundancyFreeHam

namespace L8

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

lemma pX : pauli1 1 = !![0, 1; 1, 0] := rfl
lemma pY : pauli1 2 = !![0, -Complex.I; Complex.I, 0] := rfl
lemma pZ : pauli1 3 = !![1, 0; 0, -1] := rfl
lemma p0 : pauli1 0 = 1 := rfl

lemma XX : pauli1 1 * pauli1 1 = 1 := by
  rw [pX]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma YY : pauli1 2 * pauli1 2 = 1 := by
  rw [pY]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
lemma ZZ : pauli1 3 * pauli1 3 = 1 := by
  rw [pZ]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma herm1 (k : Fin 4) : (pauli1 k)ᴴ = pauli1 k := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, Matrix.conjTranspose_apply]

/-- `S = X + Y + Z`, `T = X + Z`. -/
def S : M2 := pauli1 1 + pauli1 2 + pauli1 3
def T : M2 := pauli1 1 + pauli1 3

lemma S_herm : Sᴴ = S := by
  unfold S; rw [conjTranspose_add, conjTranspose_add, herm1, herm1, herm1]
lemma T_herm : Tᴴ = T := by
  unfold T; rw [conjTranspose_add, herm1, herm1]

/-- anticommutators with `S` -/
lemma anti_SX : pauli1 1 * S + S * pauli1 1 = (2 : ℂ) • 1 := by
  unfold S; rw [pX, pY, pZ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
lemma anti_SY : pauli1 2 * S + S * pauli1 2 = (2 : ℂ) • 1 := by
  unfold S; rw [pX, pY, pZ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
lemma anti_SZ : pauli1 3 * S + S * pauli1 3 = (2 : ℂ) • 1 := by
  unfold S; rw [pX, pY, pZ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma succ0 : (Fin.succ (0 : Fin 3)) = (1 : Fin 4) := rfl
lemma succ1 : (Fin.succ (1 : Fin 3)) = (2 : Fin 4) := rfl
lemma succ2 : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl

lemma anti_S (k : Fin 3) : pauli1 k.succ * S + S * pauli1 k.succ = (2 : ℂ) • 1 := by
  fin_cases k
  · exact anti_SX
  · exact anti_SY
  · exact anti_SZ

lemma anti_TX : pauli1 1 * T + T * pauli1 1 = (2 : ℂ) • 1 := by
  unfold T; rw [pX, pZ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
lemma anti_TZ : pauli1 3 * T + T * pauli1 3 = (2 : ℂ) • 1 := by
  unfold T; rw [pX, pZ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma SS : S * S = (3 : ℂ) • 1 := by
  unfold S; rw [pX, pY, pZ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
lemma TT : T * T = (2 : ℂ) • 1 := by
  unfold T; rw [pX, pZ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma sq_one (k : Fin 3) : pauli1 k.succ * pauli1 k.succ = 1 := by
  fin_cases k
  · exact XX
  · exact YY
  · exact ZZ

lemma herm_succ (k : Fin 3) : (pauli1 k.succ)ᴴ = pauli1 k.succ := herm1 _

/-- `Σ_µ σ^µ_{ij} σ^µ_{kl} = 2 δ_{il} δ_{jk} − δ_{ij} δ_{kl}`. -/
lemma swap_id (i j k l : Fin 2) :
    ∑ mu : Fin 3, pauli1 mu.succ i j * pauli1 mu.succ k l =
      2 * (if i = l ∧ j = k then 1 else 0) - (if i = j ∧ k = l then 1 else 0) := by
  rw [Fin.sum_univ_three, succ0, succ1, succ2, pX, pY, pZ]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

section Vec

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma herm_ip {A : Matrix n n ℂ} (hA : Aᴴ = A) (u w : n → ℂ) :
    star u ⬝ᵥ (A *ᵥ w) = star (A *ᵥ u) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hA]

lemma mul_vmv (M : Matrix n n ℂ) (u w : n → ℂ) : M * vecMulVec u w = vecMulVec (M *ᵥ u) w := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma vmv_mul (M : Matrix n n ℂ) (u w : n → ℂ) : vecMulVec u w * M = vecMulVec u (w ᵥ* M) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma vmv_mul_vmv (u w u' w' : n → ℂ) :
    vecMulVec u w * vecMulVec u' w' = (w ⬝ᵥ u') • vecMulVec u w' := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma vmv_mulVec (u w v : n → ℂ) : vecMulVec u w *ᵥ v = (w ⬝ᵥ v) • u := by
  ext i
  simp only [mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

lemma trace_vmv (u w : n → ℂ) : (vecMulVec u w).trace = w ⬝ᵥ u := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl (fun k _ => by ring)

/-- Rank-one projector of a unit eigenvector of an involution `A` with `tr A = 0`, in dimension 2. -/
lemma proj_eq (v : Fin 2 → ℂ) (A : M2) (hv : star v ⬝ᵥ v = 1) (hA : Aᴴ = A) (hA2 : A * A = 1)
    (htr : A.trace = 0) (hAv : A *ᵥ v = v) :
    vecMulVec v (star v) = (1 / 2 : ℂ) • (1 + A) := by
  set E : M2 := (1 / 2 : ℂ) • (1 + A) with hE
  set P : M2 := vecMulVec v (star v) with hP
  have hEv : E *ᵥ v = v := by
    rw [hE, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hAv]
    ext i; simp [Pi.smul_apply]; ring
  have hEh : Eᴴ = E := by
    rw [hE, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hA]; congr 1; simp
  have hEE : E * E = E := by
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hA2]
    rw [show (1 : M2) + A + (A + 1) = (2 : ℂ) • (1 + A) by
      rw [two_smul]; abel]
    rw [smul_smul]; norm_num
  have hEP : E * P = P := by rw [hP, mul_vmv, hEv]
  have hPE : P * E = P := by
    rw [hP, vmv_mul]
    congr 1
    have : star v ᵥ* E = star (Eᴴ *ᵥ v) := by rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
    rw [this, hEh, hEv]
  have hPP : P * P = P := by rw [hP, vmv_mul_vmv, hv, one_smul]
  set Q := E - P with hQ
  have hQh : Qᴴ = Q := by
    rw [hQ, conjTranspose_sub, hEh, hP]
    congr 1
    ext i j; simp [vecMulVec_apply, mul_comm]
  have hQQ : Qᴴ * Q = Q := by
    rw [hQh, hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hEE, hEP, hPE, hPP]; abel
  have htrQ : Q.trace = 0 := by
    rw [hQ, trace_sub, hE, trace_smul, trace_add, trace_one, htr, hP, trace_vmv]
    rw [show star v ⬝ᵥ v = 1 from hv]
    simp
  have hpsd := posSemidef_conjTranspose_mul_self Q
  have h0 : Qᴴ * Q = 0 := hpsd.trace_eq_zero_iff.mp (by rw [hQQ, htrQ])
  have hQ0 : Q = 0 := conjTranspose_mul_self_eq_zero.mp h0
  rw [hQ, sub_eq_zero] at hQ0
  exact hQ0.symm

end Vec

section Consts

lemma s3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
lemma s6eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
lemma s3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
lemma s2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
lemma s6pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)

lemma Rsq : gadgetR ^ 2 = 6 + 2 * Real.sqrt 6 := by
  unfold gadgetR; exact Real.sq_sqrt (by have := s6pos; linarith)
lemma rsq : gadgetr ^ 2 = 6 - 2 * Real.sqrt 6 := by
  unfold gadgetr
  apply Real.sq_sqrt
  have h : Real.sqrt 6 ≤ 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith
lemma Rpos : 0 < gadgetR := Real.sqrt_pos.mpr (by have := s6pos; linarith)
lemma rpos : 0 < gadgetr := by
  unfold gadgetr
  apply Real.sqrt_pos.mpr
  have h : Real.sqrt 6 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- `λ = √3 + √2`, `μ = √3 − √2`. -/
lemma lamsq : (Real.sqrt 3 + Real.sqrt 2) ^ 2 + 1 = gadgetR ^ 2 := by
  rw [Rsq, s6eq]; nlinarith [s3sq, s2sq]
lemma musq : (Real.sqrt 3 - Real.sqrt 2) ^ 2 + 1 = gadgetr ^ 2 := by
  rw [rsq, s6eq]; nlinarith [s3sq, s2sq]

lemma R_sub_r : 1 ≤ gadgetR - gadgetr := by
  have hR := Rsq; have hr := rsq; have hRp := Rpos; have hrp := rpos
  have h6 : (2 : ℝ) ≤ Real.sqrt 6 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hr2 : gadgetr ≤ 2 := by nlinarith
  nlinarith

end Consts

section Proj

lemma XZ_anti : pauli1 1 * pauli1 3 + pauli1 3 * pauli1 1 = 0 := by
  rw [pX, pZ]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma trX : (pauli1 1).trace = 0 := by rw [pX]; simp [Matrix.trace, Fin.sum_univ_two]
lemma trY : (pauli1 2).trace = 0 := by rw [pY]; simp [Matrix.trace, Fin.sum_univ_two]
lemma trZ : (pauli1 3).trace = 0 := by rw [pZ]; simp [Matrix.trace, Fin.sum_univ_two]
lemma trS : S.trace = 0 := by unfold S; rw [trace_add, trace_add, trX, trY, trZ]; ring
lemma trT : T.trace = 0 := by unfold T; rw [trace_add, trX, trZ]; ring

lemma Oa_eq : gadgetOa = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ • S := rfl
lemma Ob_eq : gadgetOb = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • T := rfl

lemma real_inv_herm (x : ℝ) (M : M2) (hM : Mᴴ = M) : (((x : ℝ) : ℂ)⁻¹ • M)ᴴ = ((x : ℝ) : ℂ)⁻¹ • M := by
  rw [conjTranspose_smul, hM]; congr 1; simp

lemma real_herm (x : ℝ) (M : M2) (hM : Mᴴ = M) : (((x : ℝ) : ℂ) • M)ᴴ = ((x : ℝ) : ℂ) • M := by
  rw [conjTranspose_smul, hM]; congr 1; simp

lemma Oa_herm : gadgetOaᴴ = gadgetOa := by rw [Oa_eq]; exact real_inv_herm _ _ S_herm
lemma Ob_herm : gadgetObᴴ = gadgetOb := by rw [Ob_eq]; exact real_inv_herm _ _ T_herm

lemma Oa_sq : gadgetOa * gadgetOa = 1 := by
  rw [Oa_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, SS, smul_smul]
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s3pos.ne'
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast s3sq
  rw [show ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * 3 = 1 by
    rw [← h3]; field_simp, one_smul]

lemma Ob_sq : gadgetOb * gadgetOb = 1 := by
  rw [Ob_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, TT, smul_smul]
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s2pos.ne'
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast s2sq
  rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = 1 by
    rw [← h2]; field_simp, one_smul]

lemma Oa_tr : gadgetOa.trace = 0 := by rw [Oa_eq, trace_smul, trS, smul_zero]
lemma Ob_tr : gadgetOb.trace = 0 := by rw [Ob_eq, trace_smul, trT, smul_zero]

/-- `(X + ν Z)/ρ`. -/
noncomputable def Acg (ρ ν : ℝ) : M2 :=
  (((1 / ρ : ℝ)) : ℂ) • (pauli1 1 + ((ν : ℝ) : ℂ) • pauli1 3)

lemma Acg_herm (ρ ν : ℝ) : (Acg ρ ν)ᴴ = Acg ρ ν := by
  unfold Acg
  rw [real_herm _ _ (by rw [conjTranspose_add, herm1, real_herm _ _ (herm1 3)])]

lemma Acg_sq (ρ ν : ℝ) (hρ : ρ ≠ 0) (h : ν ^ 2 + 1 = ρ ^ 2) : Acg ρ ν * Acg ρ ν = 1 := by
  unfold Acg
  set L : ℂ := ((ν : ℝ) : ℂ)
  set c : ℂ := ((1 / ρ : ℝ) : ℂ)
  have hexp : (c • (pauli1 1 + L • pauli1 3)) * (c • (pauli1 1 + L • pauli1 3)) =
      (c * c) • (pauli1 1 * pauli1 1 + L • (pauli1 1 * pauli1 3 + pauli1 3 * pauli1 1) +
        (L * L) • (pauli1 3 * pauli1 3)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_add, smul_smul]
    abel_nf
    module
  rw [hexp, XX, ZZ, XZ_anti, smul_zero, add_zero]
  have hreal : (1 / ρ) * (1 / ρ) * (1 + ν * ν) = 1 := by
    rw [show 1 + ν * ν = ρ ^ 2 by rw [← h]; ring]; field_simp
  have hval : c * c * (1 + L * L) = 1 := by
    simp only [c, L]
    exact_mod_cast hreal
  rw [show (1 : M2) + (L * L) • (1 : M2) = (1 + L * L) • (1 : M2) by rw [add_smul, one_smul],
    smul_smul, hval, one_smul]

lemma Acg_tr (ρ ν : ℝ) : (Acg ρ ν).trace = 0 := by
  unfold Acg; rw [trace_smul, trace_add, trace_smul, trX, trZ]; simp

/-- `(1 + A)/2` is positive semidefinite for a Hermitian involution `A`. -/
lemma psd_half (A : M2) (hA : Aᴴ = A) (hA2 : A * A = 1) : ((1 / 2 : ℂ) • (1 + A)).PosSemidef := by
  set E : M2 := (1 / 2 : ℂ) • (1 + A) with hE
  have hEh : Eᴴ = E := by
    rw [hE, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hA]; congr 1; simp
  have hEE : E * E = E := by
    rw [hE, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hA2]
    rw [show (1 : M2) + A + (A + 1) = (2 : ℂ) • (1 + A) by
      rw [two_smul]; abel]
    rw [smul_smul]; norm_num
  have : E = Eᴴ * E := by rw [hEh, hEE]
  rw [this]; exact posSemidef_conjTranspose_mul_self E

end Proj

section Gadget

variable (B : GadgetBasis)

lemma projaP (hB : B.Valid) : vecMulVec B.aP (star B.aP) = (1 / 2 : ℂ) • (1 + gadgetOa) :=
  proj_eq _ _ hB.1 Oa_herm Oa_sq Oa_tr hB.2.2.2.2.2.2.1
lemma projaM (hB : B.Valid) : vecMulVec B.aM (star B.aM) = (1 / 2 : ℂ) • (1 + -gadgetOa) :=
  proj_eq _ _ hB.2.1 (by rw [conjTranspose_neg, Oa_herm]) (by rw [neg_mul_neg, Oa_sq])
    (by rw [trace_neg, Oa_tr, neg_zero]) (by rw [neg_mulVec, hB.2.2.2.2.2.2.2.1, neg_neg])
lemma projbP (hB : B.Valid) : vecMulVec B.bP (star B.bP) = (1 / 2 : ℂ) • (1 + gadgetOb) :=
  proj_eq _ _ hB.2.2.1 Ob_herm Ob_sq Ob_tr hB.2.2.2.2.2.2.2.2.1
lemma projbM (hB : B.Valid) : vecMulVec B.bM (star B.bM) = (1 / 2 : ℂ) • (1 + -gadgetOb) :=
  proj_eq _ _ hB.2.2.2.1 (by rw [conjTranspose_neg, Ob_herm]) (by rw [neg_mul_neg, Ob_sq])
    (by rw [trace_neg, Ob_tr, neg_zero]) (by rw [neg_mulVec, hB.2.2.2.2.2.2.2.2.2.1, neg_neg])

lemma eig_c (ν : ℝ) (v : Fin 2 → ℂ)
    (h : (-pauli1 1 - ((ν : ℝ) : ℂ) • pauli1 3) *ᵥ v = (-(gadgetR : ℂ)) • v) :
    Acg gadgetR ν *ᵥ v = v := by
  unfold Acg
  rw [Matrix.smul_mulVec]
  have h2 : (pauli1 1 + ((ν : ℝ) : ℂ) • pauli1 3) *ᵥ v = (gadgetR : ℂ) • v := by
    have : (pauli1 1 + ((ν : ℝ) : ℂ) • pauli1 3) = -(-pauli1 1 - ((ν : ℝ) : ℂ) • pauli1 3) := by
      abel
    rw [this, neg_mulVec, h, neg_smul, neg_neg]
  rw [h2, smul_smul]
  have hR : (gadgetR : ℂ) ≠ 0 := by exact_mod_cast Rpos.ne'
  rw [show (((1 / gadgetR : ℝ)) : ℂ) * (gadgetR : ℂ) = 1 by push_cast; field_simp, one_smul]

lemma lam_cast : ((-(Real.sqrt 3 + Real.sqrt 2) : ℝ) : ℂ) = -((Real.sqrt 3 + Real.sqrt 2 : ℝ) : ℂ) := by
  push_cast; ring

lemma projcP (hB : B.Valid) :
    vecMulVec B.cP (star B.cP) = (1 / 2 : ℂ) • (1 + Acg gadgetR (Real.sqrt 3 + Real.sqrt 2)) :=
  proj_eq _ _ hB.2.2.2.2.1 (Acg_herm _ _)
    (Acg_sq _ _ Rpos.ne' lamsq) (Acg_tr _ _) (eig_c _ _ hB.2.2.2.2.2.2.2.2.2.2.1)
lemma projcM (hB : B.Valid) :
    vecMulVec B.cM (star B.cM) = (1 / 2 : ℂ) • (1 + Acg gadgetR (-(Real.sqrt 3 + Real.sqrt 2))) :=
  proj_eq _ _ hB.2.2.2.2.2.1 (Acg_herm _ _)
    (Acg_sq _ _ Rpos.ne' (by rw [neg_sq]; exact lamsq)) (Acg_tr _ _)
    (eig_c _ _ (by rw [lam_cast, neg_smul, sub_neg_eq_add]; exact hB.2.2.2.2.2.2.2.2.2.2.2.1))

lemma kron3_mulVec (A B' C : M2) (u v w : Fin 2 → ℂ) :
    ((A ⊗ₖ B') ⊗ₖ C) *ᵥ (fun x : Block3 => u x.1.1 * v x.1.2 * w x.2) =
      fun x => (A *ᵥ u) x.1.1 * (B' *ᵥ v) x.1.2 * (C *ᵥ w) x.2 := by
  funext x
  simp only [mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma dot3 (u v w u' v' w' : Fin 2 → ℂ) :
    star (fun x : Block3 => u x.1.1 * v x.1.2 * w x.2) ⬝ᵥ
      (fun x : Block3 => u' x.1.1 * v' x.1.2 * w' x.2) =
      (star u ⬝ᵥ u') * (star v ⬝ᵥ v') * (star w ⬝ᵥ w') := by
  simp only [dotProduct, Pi.star_apply, star_mul', Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma proj3 (u v w : Fin 2 → ℂ) :
    proj (fun x : Block3 => u x.1.1 * v x.1.2 * w x.2) =
      (vecMulVec u (star u) ⊗ₖ vecMulVec v (star v)) ⊗ₖ vecMulVec w (star w) := by
  ext x y
  simp only [proj, vecMulVec_apply, kroneckerMap_apply, Pi.star_apply, star_mul']
  ring

lemma S_eq : pauli1 1 + pauli1 2 + pauli1 3 = ((Real.sqrt 3 : ℝ) : ℂ) • gadgetOa := by
  rw [Oa_eq, smul_smul]
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s3pos.ne'
  rw [mul_inv_cancel₀ h, one_smul]; rfl
lemma T_eq : pauli1 1 + pauli1 3 = ((Real.sqrt 2 : ℝ) : ℂ) • gadgetOb := by
  rw [Ob_eq, smul_smul]
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s2pos.ne'
  rw [mul_inv_cancel₀ h, one_smul]; rfl

lemma code0_eq : B.code 0 = fun x : Block3 => B.aP x.1.1 * B.bP x.1.2 * B.cP x.2 := rfl
lemma code1_eq : B.code 1 = fun x : Block3 => B.aM x.1.1 * B.bM x.1.2 * B.cM x.2 := rfl

lemma H_code0 (hB : B.Valid) : gadgetH *ᵥ B.code 0 = (-(gadgetR : ℂ)) • B.code 0 := by
  rw [code0_eq]; unfold gadgetH
  rw [sub_mulVec, sub_mulVec, neg_mulVec, kron3_mulVec, kron3_mulVec, kron3_mulVec, S_eq, T_eq,
    Matrix.smul_mulVec, Matrix.smul_mulVec, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1,
    Matrix.one_mulVec, Matrix.one_mulVec]
  have hc := hB.2.2.2.2.2.2.2.2.2.2.1
  rw [sub_mulVec, neg_mulVec, Matrix.smul_mulVec] at hc
  funext x
  have hk := congrFun hc x.2
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
  push_cast at hk
  linear_combination (B.aP x.1.1 * B.bP x.1.2) * hk

lemma H_code1 (hB : B.Valid) : gadgetH *ᵥ B.code 1 = (-(gadgetR : ℂ)) • B.code 1 := by
  rw [code1_eq]; unfold gadgetH
  rw [sub_mulVec, sub_mulVec, neg_mulVec, kron3_mulVec, kron3_mulVec, kron3_mulVec, S_eq, T_eq,
    Matrix.smul_mulVec, Matrix.smul_mulVec, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.1,
    Matrix.one_mulVec, Matrix.one_mulVec]
  have hc := hB.2.2.2.2.2.2.2.2.2.2.2.1
  rw [add_mulVec, neg_mulVec, Matrix.smul_mulVec] at hc
  funext x
  have hk := congrFun hc x.2
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hk
  push_cast at hk
  show _ = (-(gadgetR : ℂ)) * (B.aM x.1.1 * B.bM x.1.2 * B.cM x.2)
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (B.aM x.1.1 * B.bM x.1.2) * hk

lemma mul_proj_eig (M : Matrix Block3 Block3 ℂ) (v : Block3 → ℂ) (c : ℂ) (h : M *ᵥ v = c • v) :
    M * proj v = c • proj v := by
  unfold proj; rw [mul_vmv, h]
  ext i j; simp [vecMulVec_apply, mul_assoc]

lemma part2 (hB : B.Valid) : gadgetH * B.codeProj = (-(gadgetR : ℂ)) • B.codeProj := by
  unfold GadgetBasis.codeProj
  rw [Matrix.mul_add, mul_proj_eig _ _ _ (H_code0 B hB), mul_proj_eig _ _ _ (H_code1 B hB), smul_add]

/-- the explicit projectors -/
noncomputable def paP : M2 := (1 / 2 : ℂ) • (1 + gadgetOa)
noncomputable def paM : M2 := (1 / 2 : ℂ) • (1 + -gadgetOa)
noncomputable def pbP : M2 := (1 / 2 : ℂ) • (1 + gadgetOb)
noncomputable def pbM : M2 := (1 / 2 : ℂ) • (1 + -gadgetOb)
noncomputable def pcP : M2 := (1 / 2 : ℂ) • (1 + Acg gadgetR (Real.sqrt 3 + Real.sqrt 2))
noncomputable def pcM : M2 := (1 / 2 : ℂ) • (1 + Acg gadgetR (-(Real.sqrt 3 + Real.sqrt 2)))

lemma codeProj_eq (hB : B.Valid) :
    B.codeProj = (paP ⊗ₖ pbP) ⊗ₖ pcP + (paM ⊗ₖ pbM) ⊗ₖ pcM := by
  unfold GadgetBasis.codeProj
  rw [code0_eq, code1_eq, proj3, proj3, projaP B hB, projaM B hB, projbP B hB, projbM B hB,
    projcP B hB, projcM B hB]
  rfl

noncomputable def Kpp : M2 := -pauli1 1 - ((Real.sqrt 3 + Real.sqrt 2 : ℝ) : ℂ) • pauli1 3 +
  (gadgetr : ℂ) • 1 + ((gadgetR : ℂ) - gadgetr) • pcP
noncomputable def Kpm : M2 := -pauli1 1 - ((Real.sqrt 3 - Real.sqrt 2 : ℝ) : ℂ) • pauli1 3 +
  (gadgetr : ℂ) • 1
noncomputable def Kmp : M2 := -pauli1 1 + ((Real.sqrt 3 - Real.sqrt 2 : ℝ) : ℂ) • pauli1 3 +
  (gadgetr : ℂ) • 1
noncomputable def Kmm : M2 := -pauli1 1 + ((Real.sqrt 3 + Real.sqrt 2 : ℝ) : ℂ) • pauli1 3 +
  (gadgetr : ℂ) • 1 + ((gadgetR : ℂ) - gadgetr) • pcM

lemma one8 : (1 : Matrix Block3 Block3 ℂ) = ((1 : M2) ⊗ₖ (1 : M2)) ⊗ₖ (1 : M2) := by
  rw [one_kronecker_one, one_kronecker_one]

lemma decomp_id (hB : B.Valid) :
    gadgetH + (gadgetR : ℂ) • 1 - ((gadgetR - gadgetr : ℝ) : ℂ) • (1 - B.codeProj) =
      (paP ⊗ₖ pbP) ⊗ₖ Kpp + (paP ⊗ₖ pbM) ⊗ₖ Kpm + (paM ⊗ₖ pbP) ⊗ₖ Kmp + (paM ⊗ₖ pbM) ⊗ₖ Kmm := by
  rw [codeProj_eq B hB, one8]
  unfold gadgetH
  rw [S_eq, T_eq]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
    kroneckerMap_apply, smul_eq_mul, paP, paM, pbP, pbM, Kpp, Kpm, Kmp, Kmm]
  push_cast
  ring

lemma Kpp_eq : Kpp = ((gadgetR + gadgetr : ℝ) : ℂ) •
    ((1 / 2 : ℂ) • (1 + -Acg gadgetR (Real.sqrt 3 + Real.sqrt 2))) := by
  have hR : (gadgetR : ℂ) ≠ 0 := by exact_mod_cast Rpos.ne'
  unfold Kpp pcP Acg
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  push_cast
  field_simp
  ring
lemma Kmm_eq : Kmm = ((gadgetR + gadgetr : ℝ) : ℂ) •
    ((1 / 2 : ℂ) • (1 + -Acg gadgetR (-(Real.sqrt 3 + Real.sqrt 2)))) := by
  have hR : (gadgetR : ℂ) ≠ 0 := by exact_mod_cast Rpos.ne'
  unfold Kmm pcM Acg
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  push_cast
  field_simp
  ring
lemma Kpm_eq : Kpm = ((2 * gadgetr : ℝ) : ℂ) •
    ((1 / 2 : ℂ) • (1 + -Acg gadgetr (Real.sqrt 3 - Real.sqrt 2))) := by
  have hr : (gadgetr : ℂ) ≠ 0 := by exact_mod_cast rpos.ne'
  unfold Kpm Acg
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  push_cast
  field_simp
  ring
lemma Kmp_eq : Kmp = ((2 * gadgetr : ℝ) : ℂ) •
    ((1 / 2 : ℂ) • (1 + -Acg gadgetr (-(Real.sqrt 3 - Real.sqrt 2)))) := by
  have hr : (gadgetr : ℂ) ≠ 0 := by exact_mod_cast rpos.ne'
  unfold Kmp Acg
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

lemma psd_neg_half (ρ ν : ℝ) (hρ : ρ ≠ 0) (h : ν ^ 2 + 1 = ρ ^ 2) :
    ((1 / 2 : ℂ) • (1 + -Acg ρ ν)).PosSemidef :=
  psd_half _ (by rw [conjTranspose_neg, Acg_herm]) (by rw [neg_mul_neg, Acg_sq _ _ hρ h])

lemma psd_rsmul {k : Type*} [Fintype k] (c : ℝ) (hc : 0 ≤ c) (M : Matrix k k ℂ) (hM : M.PosSemidef) :
    ((c : ℂ) • M).PosSemidef :=
  hM.smul (by exact_mod_cast hc)

lemma Kpp_psd : Kpp.PosSemidef := by
  rw [Kpp_eq]
  exact psd_rsmul _ (by linarith [Rpos, rpos]) _ (psd_neg_half _ _ Rpos.ne' lamsq)
lemma Kmm_psd : Kmm.PosSemidef := by
  rw [Kmm_eq]
  exact psd_rsmul _ (by linarith [Rpos, rpos]) _ (psd_neg_half _ _ Rpos.ne' (by rw [neg_sq]; exact lamsq))
lemma Kpm_psd : Kpm.PosSemidef := by
  rw [Kpm_eq]
  exact psd_rsmul _ (by linarith [rpos]) _ (psd_neg_half _ _ rpos.ne' musq)
lemma Kmp_psd : Kmp.PosSemidef := by
  rw [Kmp_eq]
  exact psd_rsmul _ (by linarith [rpos]) _ (psd_neg_half _ _ rpos.ne' (by rw [neg_sq]; exact musq))

lemma paP_psd (hB : B.Valid) : paP.PosSemidef := by
  rw [paP, ← projaP B hB]; exact posSemidef_vecMulVec_self_star _
lemma paM_psd (hB : B.Valid) : paM.PosSemidef := by
  rw [paM, ← projaM B hB]; exact posSemidef_vecMulVec_self_star _
lemma pbP_psd (hB : B.Valid) : pbP.PosSemidef := by
  rw [pbP, ← projbP B hB]; exact posSemidef_vecMulVec_self_star _
lemma pbM_psd (hB : B.Valid) : pbM.PosSemidef := by
  rw [pbM, ← projbM B hB]; exact posSemidef_vecMulVec_self_star _

lemma part3 (hB : B.Valid) :
    (gadgetH + (gadgetR : ℂ) • 1 - ((gadgetR - gadgetr : ℝ) : ℂ) • (1 - B.codeProj)).PosSemidef := by
  rw [decomp_id B hB]
  refine ((((paP_psd B hB).kronecker (pbP_psd B hB)).kronecker Kpp_psd).add
    (((paP_psd B hB).kronecker (pbM_psd B hB)).kronecker Kpm_psd)).add
    (((paM_psd B hB).kronecker (pbP_psd B hB)).kronecker Kmp_psd) |>.add
    (((paM_psd B hB).kronecker (pbM_psd B hB)).kronecker Kmm_psd)

lemma aPaM (hB : B.Valid) : star B.aP ⬝ᵥ B.aM = 0 := by
  have h := herm_ip Oa_herm B.aP B.aM
  rw [hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, dotProduct_neg] at h
  have : (2 : ℂ) * (star B.aP ⬝ᵥ B.aM) = 0 := by linear_combination -h
  simpa using this

lemma c00 (hB : B.Valid) : star (B.code 0) ⬝ᵥ B.code 0 = 1 := by
  rw [code0_eq, dot3, hB.1, hB.2.2.1, hB.2.2.2.2.1]; ring
lemma c11 (hB : B.Valid) : star (B.code 1) ⬝ᵥ B.code 1 = 1 := by
  rw [code1_eq, dot3, hB.2.1, hB.2.2.2.1, hB.2.2.2.2.2.1]; ring
lemma c01 (hB : B.Valid) : star (B.code 0) ⬝ᵥ B.code 1 = 0 := by
  rw [code0_eq, code1_eq, dot3, aPaM B hB]; ring
lemma c10 (hB : B.Valid) : star (B.code 1) ⬝ᵥ B.code 0 = 0 := by
  have h := c01 B hB
  have : star (B.code 1) ⬝ᵥ B.code 0 = star (star (B.code 0) ⬝ᵥ B.code 1) := by
    rw [Matrix.star_dotProduct]
  rw [this, h, star_zero]

lemma proj_herm {k : Type*} [Fintype k] (v : k → ℂ) : (proj v)ᴴ = proj v := by
  unfold proj; ext i j; simp [vecMulVec_apply, conjTranspose_apply, mul_comm]

lemma P_herm : B.codeProjᴴ = B.codeProj := by
  unfold GadgetBasis.codeProj; rw [conjTranspose_add, proj_herm, proj_herm]

lemma P_mulVec (y : Block3 → ℂ) :
    B.codeProj *ᵥ y = (star (B.code 0) ⬝ᵥ y) • B.code 0 + (star (B.code 1) ⬝ᵥ y) • B.code 1 := by
  unfold GadgetBasis.codeProj proj; rw [add_mulVec, vmv_mulVec, vmv_mulVec]

lemma P_code0 (hB : B.Valid) : B.codeProj *ᵥ B.code 0 = B.code 0 := by
  rw [P_mulVec, c00 B hB, c10 B hB]; simp
lemma P_code1 (hB : B.Valid) : B.codeProj *ᵥ B.code 1 = B.code 1 := by
  rw [P_mulVec, c01 B hB, c11 B hB]; simp

lemma P_sq (hB : B.Valid) : B.codeProj * B.codeProj = B.codeProj := by
  unfold GadgetBasis.codeProj proj
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, vmv_mul_vmv, vmv_mul_vmv, vmv_mul_vmv,
    vmv_mul_vmv, c00 B hB, c01 B hB, c10 B hB, c11 B hB]
  simp

lemma QP_psd (hB : B.Valid) : (1 - B.codeProj).PosSemidef := by
  have hE : (1 - B.codeProj)ᴴ = 1 - B.codeProj := by
    rw [conjTranspose_sub, conjTranspose_one, P_herm]
  have hEE : (1 - B.codeProj) * (1 - B.codeProj) = 1 - B.codeProj := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, P_sq B hB]; abel
  have : 1 - B.codeProj = (1 - B.codeProj)ᴴ * (1 - B.codeProj) := by rw [hE, hEE]
  rw [this]; exact posSemidef_conjTranspose_mul_self _

lemma part4 (hB : B.Valid) :
    (((gadgetR - gadgetr : ℝ) : ℂ) • (1 - B.codeProj) - (1 - B.codeProj)).PosSemidef := by
  have : ((gadgetR - gadgetr : ℝ) : ℂ) • (1 - B.codeProj) - (1 - B.codeProj) =
      ((gadgetR - gadgetr - 1 : ℝ) : ℂ) • (1 - B.codeProj) := by
    rw [show ((gadgetR - gadgetr - 1 : ℝ) : ℂ) = ((gadgetR - gadgetr : ℝ) : ℂ) - 1 by push_cast; ring,
      sub_smul, one_smul]
  rw [this]
  exact psd_rsmul _ (by linarith [R_sub_r]) _ (QP_psd B hB)

/-- `H + R ⪰ 0`. -/
lemma HR_psd (hB : B.Valid) : (gadgetH + (gadgetR : ℂ) • 1).PosSemidef := by
  have h1 := part3 B hB
  have h2 := psd_rsmul (gadgetR - gadgetr) (by linarith [R_sub_r]) _ (QP_psd B hB)
  have := h1.add h2
  rwa [sub_add_cancel] at this

lemma part1a (hB : B.Valid) :
    Module.End.eigenspace (Matrix.toLin' gadgetH) (-(gadgetR : ℂ)) =
      LinearMap.range (Matrix.toLin' B.codeProj) := by
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_range, toLin'_apply]
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    rw [toLin'_apply]
    -- `(1 - P) x = 0`
    set y := (1 - B.codeProj) *ᵥ x with hy
    have hD := (part3 B hB).dotProduct_mulVec_nonneg x
    have hHR : (gadgetH + (gadgetR : ℂ) • 1) *ᵥ x = 0 := by
      rw [add_mulVec, hx, smul_mulVec, one_mulVec, neg_smul, neg_add_cancel]
    rw [sub_mulVec, hHR, smul_mulVec, zero_sub, dotProduct_neg, dotProduct_smul] at hD
    have hyy : star x ⬝ᵥ ((1 - B.codeProj) *ᵥ x) = star y ⬝ᵥ y := by
      have hE : (1 - B.codeProj)ᴴ = 1 - B.codeProj := by
        rw [conjTranspose_sub, conjTranspose_one, P_herm]
      have hEE : (1 - B.codeProj) * (1 - B.codeProj) = 1 - B.codeProj := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, P_sq B hB]; abel
      rw [hy, ← herm_ip hE, mulVec_mulVec, hEE]
    rw [hyy] at hD
    have hpos : 0 ≤ star y ⬝ᵥ y := dotProduct_star_self_nonneg y
    have hc : (0 : ℝ) < gadgetR - gadgetr := by linarith [R_sub_r]
    have hzero : star y ⬝ᵥ y = 0 := by
      have h3 : 0 ≤ -(((gadgetR - gadgetr : ℝ) : ℂ) * (star y ⬝ᵥ y)) := by simpa [smul_eq_mul] using hD
      have h4 : ((gadgetR - gadgetr : ℝ) : ℂ) * (star y ⬝ᵥ y) ≤ 0 := by
        rw [le_neg, neg_zero] at h3; simpa using h3
      have h5 : 0 ≤ ((gadgetR - gadgetr : ℝ) : ℂ) * (star y ⬝ᵥ y) :=
        mul_nonneg (by exact_mod_cast hc.le) hpos
      have h6 : ((gadgetR - gadgetr : ℝ) : ℂ) * (star y ⬝ᵥ y) = 0 := le_antisymm h4 h5
      rcases mul_eq_zero.mp h6 with h | h
      · exfalso; have : (gadgetR - gadgetr : ℝ) = 0 := by exact_mod_cast h
        linarith
      · exact h
    have hy0 : y = 0 := dotProduct_star_self_eq_zero.mp hzero
    rw [hy, sub_mulVec, one_mulVec, sub_eq_zero] at hy0
    exact hy0.symm
  · rintro ⟨w, rfl⟩
    rw [toLin'_apply, mulVec_mulVec, part2 B hB, smul_mulVec]

lemma part1b (hB : B.Valid) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' B.codeProj)) = 2 := by
  have hrange : LinearMap.range (Matrix.toLin' B.codeProj) =
      Submodule.span ℂ (Set.range ![B.code 0, B.code 1]) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [toLin'_apply, P_mulVec]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨B.code 0, by rw [toLin'_apply, P_code0 B hB]; rfl⟩
      · exact ⟨B.code 1, by rw [toLin'_apply, P_code1 B hB]; rfl⟩
  have hli : LinearIndependent ℂ ![B.code 0, B.code 1] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun v => star (B.code 0) ⬝ᵥ v) hst
    have h1 := congrArg (fun v => star (B.code 1) ⬝ᵥ v) hst
    simp only [dotProduct_add, dotProduct_smul, c00 B hB, c01 B hB, c10 B hB, c11 B hB,
      smul_eq_mul, dotProduct_zero] at h0 h1
    constructor
    · simpa using h0
    · simpa using h1
  rw [hrange, finrank_span_eq_card hli]
  simp

lemma part1c (hB : B.Valid) : ∀ μ ∈ spectrum ℂ gadgetH, -gadgetR ≤ μ.re := by
  intro μ hμ
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have hxe : gadgetH *ᵥ x = μ • x := by
    have := hx.apply_eq_smul; rwa [toLin'_apply] at this
  have hx0 : x ≠ 0 := hx.2
  have hD := (HR_psd B hB).dotProduct_mulVec_nonneg x
  rw [add_mulVec, hxe, smul_mulVec, one_mulVec, ← add_smul, dotProduct_smul, smul_eq_mul] at hD
  have hn : 0 < star x ⬝ᵥ x := by
    rcases (dotProduct_star_self_nonneg x).lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_star_self_eq_zero.mp h.symm) hx0
  -- real parts
  have hnre : 0 < (star x ⬝ᵥ x).re := (Complex.pos_iff.mp hn).1
  have hnim : (star x ⬝ᵥ x).im = 0 := (Complex.pos_iff.mp hn).2.symm
  have h2 := (Complex.nonneg_iff.mp hD).1
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, hnim, mul_zero, sub_zero] at h2
  have : 0 ≤ μ.re + gadgetR := by
    by_contra hc
    push Not at hc
    nlinarith
  linarith

/-! ### The compressed couplings -/

lemma anti_exp (A σ : M2) (v : Fin 2 → ℂ) (e : ℝ) (he : e ≠ 0) (hA : Aᴴ = A)
    (hv : star v ⬝ᵥ v = 1) (hAv : A *ᵥ v = (e : ℂ) • v)
    (hanti : σ * A + A * σ = (2 : ℂ) • 1) : star v ⬝ᵥ (σ *ᵥ v) = ((e : ℂ))⁻¹ := by
  have h1 : star v ⬝ᵥ ((σ * A + A * σ) *ᵥ v) = 2 := by
    rw [hanti, smul_mulVec, one_mulVec, dotProduct_smul, hv]; simp
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hAv, mulVec_smul,
    dotProduct_smul, herm_ip hA v (σ *ᵥ v), hAv, star_smul, smul_dotProduct] at h1
  have hst : star (e : ℂ) = (e : ℂ) := Complex.conj_ofReal e
  rw [hst] at h1
  simp only [smul_eq_mul] at h1
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast he
  field_simp
  linear_combination h1 / 2

lemma two_mul_dot (u w v : Fin 2 → ℂ) (A C : M2) :
    (star u ⬝ᵥ (A *ᵥ w)) * (star w ⬝ᵥ (C *ᵥ v)) =
      star u ⬝ᵥ ((A * vecMulVec w (star w) * C) *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, vmv_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul,
    mul_comm]

lemma swap_dot (u v u' v' : Fin 2 → ℂ) :
    ∑ mu : Fin 3, (star u ⬝ᵥ (pauli1 mu.succ *ᵥ v)) * (star u' ⬝ᵥ (pauli1 mu.succ *ᵥ v')) =
      2 * ((star u ⬝ᵥ v') * (star u' ⬝ᵥ v)) - (star u ⬝ᵥ v) * (star u' ⬝ᵥ v') := by
  rw [Fin.sum_univ_three, succ0, succ1, succ2, pX, pY, pZ]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply]
  simp
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma herm_swap (σ : M2) (hσ : σᴴ = σ) (u w : Fin 2 → ℂ) :
    star w ⬝ᵥ (σ *ᵥ u) = star (star u ⬝ᵥ (σ *ᵥ w)) := by
  rw [herm_ip hσ, Matrix.star_dotProduct]

lemma SaP (hB : B.Valid) : S *ᵥ B.aP = ((Real.sqrt 3 : ℝ) : ℂ) • B.aP := by
  have h : S = ((Real.sqrt 3 : ℝ) : ℂ) • gadgetOa := S_eq
  rw [h, smul_mulVec, hB.2.2.2.2.2.2.1]
lemma SaM (hB : B.Valid) : S *ᵥ B.aM = ((-Real.sqrt 3 : ℝ) : ℂ) • B.aM := by
  have h : S = ((Real.sqrt 3 : ℝ) : ℂ) • gadgetOa := S_eq
  rw [h, smul_mulVec, hB.2.2.2.2.2.2.2.1]; push_cast; rw [smul_neg, neg_smul]
lemma TbP (hB : B.Valid) : T *ᵥ B.bP = ((Real.sqrt 2 : ℝ) : ℂ) • B.bP := by
  have h : T = ((Real.sqrt 2 : ℝ) : ℂ) • gadgetOb := T_eq
  rw [h, smul_mulVec, hB.2.2.2.2.2.2.2.2.1]
lemma TbM (hB : B.Valid) : T *ᵥ B.bM = ((-Real.sqrt 2 : ℝ) : ℂ) • B.bM := by
  have h : T = ((Real.sqrt 2 : ℝ) : ℂ) • gadgetOb := T_eq
  rw [h, smul_mulVec, hB.2.2.2.2.2.2.2.2.2.1]; push_cast; rw [smul_neg, neg_smul]

lemma s3ne : Real.sqrt 3 ≠ 0 := s3pos.ne'
lemma s2ne : Real.sqrt 2 ≠ 0 := s2pos.ne'
lemma ns3ne : -Real.sqrt 3 ≠ 0 := neg_ne_zero.mpr s3ne
lemma ns2ne : -Real.sqrt 2 ≠ 0 := neg_ne_zero.mpr s2ne

lemma dPa (hB : B.Valid) (mu : Fin 3) :
    star B.aP ⬝ᵥ (pauli1 mu.succ *ᵥ B.aP) = (((Real.sqrt 3 : ℝ) : ℂ))⁻¹ :=
  anti_exp S _ _ _ s3ne S_herm hB.1 (SaP B hB) (anti_S mu)
lemma dMa (hB : B.Valid) (mu : Fin 3) :
    star B.aM ⬝ᵥ (pauli1 mu.succ *ᵥ B.aM) = (((-Real.sqrt 3 : ℝ) : ℂ))⁻¹ :=
  anti_exp S _ _ _ ns3ne S_herm hB.2.1 (SaM B hB) (anti_S mu)
lemma dPbX (hB : B.Valid) : star B.bP ⬝ᵥ (pauli1 1 *ᵥ B.bP) = (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ :=
  anti_exp T _ _ _ s2ne T_herm hB.2.2.1 (TbP B hB) anti_TX
lemma dMbX (hB : B.Valid) : star B.bM ⬝ᵥ (pauli1 1 *ᵥ B.bM) = (((-Real.sqrt 2 : ℝ) : ℂ))⁻¹ :=
  anti_exp T _ _ _ ns2ne T_herm hB.2.2.2.1 (TbM B hB) anti_TX
lemma dPbZ (hB : B.Valid) : star B.bP ⬝ᵥ (pauli1 3 *ᵥ B.bP) = (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ :=
  anti_exp T _ _ _ s2ne T_herm hB.2.2.1 (TbP B hB) anti_TZ
lemma dMbZ (hB : B.Valid) : star B.bM ⬝ᵥ (pauli1 3 *ᵥ B.bM) = (((-Real.sqrt 2 : ℝ) : ℂ))⁻¹ :=
  anti_exp T _ _ _ ns2ne T_herm hB.2.2.2.1 (TbM B hB) anti_TZ

lemma bPbM (hB : B.Valid) : star B.bP ⬝ᵥ B.bM = 0 := by
  have h := herm_ip Ob_herm B.bP B.bM
  rw [hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, dotProduct_neg] at h
  have : (2 : ℂ) * (star B.bP ⬝ᵥ B.bM) = 0 := by linear_combination -h
  simpa using this

/-- `ζ = −β`. -/
lemma zeta_eq (hB : B.Valid) :
    star B.bP ⬝ᵥ (pauli1 3 *ᵥ B.bM) = -(star B.bP ⬝ᵥ (pauli1 1 *ᵥ B.bM)) := by
  have h : star B.bP ⬝ᵥ (T *ᵥ B.bM) = 0 := by
    rw [TbM B hB, dotProduct_smul, bPbM B hB, smul_zero]
  unfold T at h
  rw [add_mulVec, dotProduct_add] at h
  linear_combination h

lemma sum_alpha (hB : B.Valid) :
    ∑ mu : Fin 3, star B.aP ⬝ᵥ (pauli1 mu.succ *ᵥ B.aM) = 0 := by
  have h : star B.aP ⬝ᵥ (S *ᵥ B.aM) = 0 := by
    rw [SaM B hB, dotProduct_smul, aPaM B hB, smul_zero]
  unfold S at h
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add] at h
  rw [Fin.sum_univ_three, succ0, succ1, succ2]
  exact h

lemma sum_alpha_sq (hB : B.Valid) :
    ∑ mu : Fin 3, (star B.aP ⬝ᵥ (pauli1 mu.succ *ᵥ B.aM)) * (star B.aP ⬝ᵥ (pauli1 mu.succ *ᵥ B.aM)) = 0 := by
  rw [swap_dot, aPaM B hB]; ring

lemma sum_alpha_abs (hB : B.Valid) :
    ∑ mu : Fin 3, (star B.aP ⬝ᵥ (pauli1 mu.succ *ᵥ B.aM)) * (star B.aM ⬝ᵥ (pauli1 mu.succ *ᵥ B.aP)) = 2 := by
  rw [swap_dot, hB.1, hB.2.1, aPaM B hB]; ring

lemma projM_eq (hB : B.Valid) : vecMulVec B.aM (star B.aM) = 1 - vecMulVec B.aP (star B.aP) := by
  rw [projaM B hB, projaP B hB]
  ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
lemma projbM_eq (hB : B.Valid) : vecMulVec B.bM (star B.bM) = 1 - vecMulVec B.bP (star B.bP) := by
  rw [projbM B hB, projbP B hB]
  ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring

lemma alpha_abs (hB : B.Valid) (mu : Fin 3) :
    (star B.aP ⬝ᵥ (pauli1 mu.succ *ᵥ B.aM)) * (star B.aM ⬝ᵥ (pauli1 mu.succ *ᵥ B.aP)) = 2 / 3 := by
  rw [two_mul_dot, projM_eq B hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sq_one,
    sub_mulVec, dotProduct_sub, one_mulVec, hB.1, ← two_mul_dot, dPa B hB]
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast s3sq
  have hne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s3ne
  field_simp
  linear_combination h3

lemma beta_abs (hB : B.Valid) :
    (star B.bP ⬝ᵥ (pauli1 1 *ᵥ B.bM)) * (star B.bM ⬝ᵥ (pauli1 1 *ᵥ B.bP)) = 1 / 2 := by
  rw [two_mul_dot, projbM_eq B hB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, XX,
    sub_mulVec, dotProduct_sub, one_mulVec, hB.2.2.1, ← two_mul_dot, dPbX B hB]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast s2sq
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s2ne
  field_simp
  linear_combination h2

lemma anti_exp' (A σ : M2) (v : Fin 2 → ℂ) (e : ℝ) (c : ℂ) (he : e ≠ 0) (hA : Aᴴ = A)
    (hv : star v ⬝ᵥ v = 1) (hAv : A *ᵥ v = (e : ℂ) • v)
    (hanti : σ * A + A * σ = (2 * c : ℂ) • 1) : star v ⬝ᵥ (σ *ᵥ v) = c / (e : ℂ) := by
  have h1 : star v ⬝ᵥ ((σ * A + A * σ) *ᵥ v) = 2 * c := by
    rw [hanti, smul_mulVec, one_mulVec, dotProduct_smul, hv]; simp
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, hAv, mulVec_smul,
    dotProduct_smul, herm_ip hA v (σ *ᵥ v), hAv, star_smul, smul_dotProduct] at h1
  have hst : star (e : ℂ) = (e : ℂ) := Complex.conj_ofReal e
  rw [hst] at h1
  simp only [smul_eq_mul] at h1
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast he
  field_simp
  linear_combination h1 / 2

lemma Acg_anti_Z (ρ ν : ℝ) :
    pauli1 3 * Acg ρ ν + Acg ρ ν * pauli1 3 = (2 * (((ν / ρ : ℝ)) : ℂ)) • 1 := by
  unfold Acg
  rw [pX, pZ]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    push_cast <;> ring

lemma Acg_neg (ρ ν : ℝ) :
    Acg ρ (-ν) = Acg ρ ν - ((2 * (ν / ρ) : ℝ) : ℂ) • pauli1 3 := by
  unfold Acg
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma chi_eq (hB : B.Valid) : star B.cP ⬝ᵥ B.cM = (gadgetChi : ℂ) := by
  set lam : ℝ := Real.sqrt 3 + Real.sqrt 2
  have hAP : Acg gadgetR lam *ᵥ B.cP = B.cP := eig_c _ _ hB.2.2.2.2.2.2.2.2.2.2.1
  have hZ : star B.cP ⬝ᵥ (pauli1 3 *ᵥ B.cP) = ((lam / gadgetR : ℝ) : ℂ) / ((1 : ℝ) : ℂ) :=
    anti_exp' (Acg gadgetR lam) (pauli1 3) B.cP 1 _ one_ne_zero (Acg_herm _ _) hB.2.2.2.2.1
      (by rw [hAP]; simp) (Acg_anti_Z _ _)
  have hsq : (star B.cP ⬝ᵥ B.cM) * (star B.cM ⬝ᵥ B.cP) = (((1 / gadgetR ^ 2 : ℝ)) : ℂ) := by
    have e1 : (star B.cP ⬝ᵥ B.cM) * (star B.cM ⬝ᵥ B.cP) =
        star B.cP ⬝ᵥ (vecMulVec B.cM (star B.cM) *ᵥ B.cP) := by
      rw [vmv_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
    rw [e1, projcM B hB, Acg_neg, smul_mulVec, add_mulVec, sub_mulVec, one_mulVec, hAP,
      smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, hZ,
      hB.2.2.2.2.1]
    have hR := Rpos.ne'
    have hl : lam ^ 2 + 1 = gadgetR ^ 2 := lamsq
    simp only [smul_eq_mul]
    push_cast
    have hRc : (gadgetR : ℂ) ≠ 0 := by exact_mod_cast hR
    have hlc : (lam : ℂ) ^ 2 + 1 = (gadgetR : ℂ) ^ 2 := by exact_mod_cast hl
    have hlamc : (lam : ℂ) = ((Real.sqrt 3 : ℝ) : ℂ) + ((Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [lam]; push_cast; ring
    field_simp
    linear_combination (-2 : ℂ) * hlc + (2 * (lam : ℂ)) * hlamc
  have hpos := hB.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hpos
  set w := star B.cP ⬝ᵥ B.cM with hw
  have hconj : star B.cM ⬝ᵥ B.cP = star w := by rw [hw, Matrix.star_dotProduct]
  have hwreal : w = (w.re : ℂ) := Complex.ext rfl (by simp [← him])
  have hstar : star w = w := by
    rw [hwreal]; exact Complex.conj_ofReal _
  rw [hconj, hstar, hwreal] at hsq
  have hsq' : w.re * w.re = 1 / gadgetR ^ 2 := by exact_mod_cast hsq
  have hval : w.re = 1 / gadgetR := by
    have hR := Rpos
    have h1 : (w.re - 1 / gadgetR) * (w.re + 1 / gadgetR) = 0 := by
      field_simp; field_simp at hsq'; linear_combination hsq'
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · have : 0 < 1 / gadgetR := by positivity
      linarith
  rw [hwreal, hval]; rfl

lemma comp00 (A B' C : M2) : B.compress ((A ⊗ₖ B') ⊗ₖ C) 0 0 =
    (star B.aP ⬝ᵥ (A *ᵥ B.aP)) * (star B.bP ⬝ᵥ (B' *ᵥ B.bP)) * (star B.cP ⬝ᵥ (C *ᵥ B.cP)) := by
  unfold GadgetBasis.compress; rw [code0_eq, kron3_mulVec, dot3]
lemma comp01 (A B' C : M2) : B.compress ((A ⊗ₖ B') ⊗ₖ C) 0 1 =
    (star B.aP ⬝ᵥ (A *ᵥ B.aM)) * (star B.bP ⬝ᵥ (B' *ᵥ B.bM)) * (star B.cP ⬝ᵥ (C *ᵥ B.cM)) := by
  unfold GadgetBasis.compress; rw [code0_eq, code1_eq, kron3_mulVec, dot3]
lemma comp10 (A B' C : M2) : B.compress ((A ⊗ₖ B') ⊗ₖ C) 1 0 =
    (star B.aM ⬝ᵥ (A *ᵥ B.aP)) * (star B.bM ⬝ᵥ (B' *ᵥ B.bP)) * (star B.cM ⬝ᵥ (C *ᵥ B.cP)) := by
  unfold GadgetBasis.compress; rw [code0_eq, code1_eq, kron3_mulVec, dot3]
lemma comp11 (A B' C : M2) : B.compress ((A ⊗ₖ B') ⊗ₖ C) 1 1 =
    (star B.aM ⬝ᵥ (A *ᵥ B.aM)) * (star B.bM ⬝ᵥ (B' *ᵥ B.bM)) * (star B.cM ⬝ᵥ (C *ᵥ B.cM)) := by
  unfold GadgetBasis.compress; rw [code1_eq, kron3_mulVec, dot3]

/-- `p = 1/√6`. -/
lemma p_eq : (((Real.sqrt 3 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * 1 =
    ((1 / Real.sqrt 6 : ℝ) : ℂ) := by
  rw [s6eq]; push_cast; ring
lemma p_eq' : (((-Real.sqrt 3 : ℝ) : ℂ))⁻¹ * (((-Real.sqrt 2 : ℝ) : ℂ))⁻¹ * 1 =
    ((1 / Real.sqrt 6 : ℝ) : ℂ) := by
  rw [s6eq]; push_cast; ring

noncomputable def alpha (mu : Fin 3) : ℂ := star B.aP ⬝ᵥ (pauli1 mu.succ *ᵥ B.aM)
noncomputable def beta : ℂ := star B.bP ⬝ᵥ (pauli1 1 *ᵥ B.bM)

lemma cMcP (hB : B.Valid) : star B.cM ⬝ᵥ B.cP = (gadgetChi : ℂ) := by
  rw [Matrix.star_dotProduct, chi_eq B hB]; exact Complex.conj_ofReal _

lemma MX00 (hB : B.Valid) (mu : Fin 3) : B.MX mu 0 0 = ((1 / Real.sqrt 6 : ℝ) : ℂ) := by
  unfold GadgetBasis.MX; rw [comp00, one_mulVec, dPa B hB, dPbX B hB, hB.2.2.2.2.1, p_eq]
lemma MX11 (hB : B.Valid) (mu : Fin 3) : B.MX mu 1 1 = ((1 / Real.sqrt 6 : ℝ) : ℂ) := by
  unfold GadgetBasis.MX; rw [comp11, one_mulVec, dMa B hB, dMbX B hB, hB.2.2.2.2.2.1, p_eq']
lemma MX01 (hB : B.Valid) (mu : Fin 3) :
    B.MX mu 0 1 = alpha B mu * beta B * (gadgetChi : ℂ) := by
  unfold GadgetBasis.MX; rw [comp01, one_mulVec, chi_eq B hB]; rfl
lemma MX10 (hB : B.Valid) (mu : Fin 3) :
    B.MX mu 1 0 = star (alpha B mu) * star (beta B) * (gadgetChi : ℂ) := by
  unfold GadgetBasis.MX; rw [comp10, one_mulVec, cMcP B hB,
    herm_swap (pauli1 mu.succ) (herm1 _) B.aP B.aM, herm_swap (pauli1 1) (herm1 _) B.bP B.bM]; rfl
lemma MZ00 (hB : B.Valid) (mu : Fin 3) : B.MZ mu 0 0 = ((1 / Real.sqrt 6 : ℝ) : ℂ) := by
  unfold GadgetBasis.MZ; rw [comp00, one_mulVec, dPa B hB, dPbZ B hB, hB.2.2.2.2.1, p_eq]
lemma MZ11 (hB : B.Valid) (mu : Fin 3) : B.MZ mu 1 1 = ((1 / Real.sqrt 6 : ℝ) : ℂ) := by
  unfold GadgetBasis.MZ; rw [comp11, one_mulVec, dMa B hB, dMbZ B hB, hB.2.2.2.2.2.1, p_eq']
lemma MZ01 (hB : B.Valid) (mu : Fin 3) :
    B.MZ mu 0 1 = alpha B mu * (-beta B) * (gadgetChi : ℂ) := by
  unfold GadgetBasis.MZ; rw [comp01, one_mulVec, chi_eq B hB, zeta_eq B hB]; rfl
lemma MZ10 (hB : B.Valid) (mu : Fin 3) :
    B.MZ mu 1 0 = star (alpha B mu) * (-star (beta B)) * (gadgetChi : ℂ) := by
  unfold GadgetBasis.MZ; rw [comp10, one_mulVec, cMcP B hB,
    herm_swap (pauli1 mu.succ) (herm1 _) B.aP B.aM, herm_swap (pauli1 3) (herm1 _) B.bP B.bM,
    zeta_eq B hB, star_neg]; rfl

lemma alpha_abs' (hB : B.Valid) (mu : Fin 3) : alpha B mu * star (alpha B mu) = 2 / 3 := by
  have h := alpha_abs B hB mu
  rw [herm_swap _ (herm1 _) B.aP B.aM] at h
  exact h
lemma beta_abs' (hB : B.Valid) : beta B * star (beta B) = 1 / 2 := by
  have h := beta_abs B hB
  rw [herm_swap _ (herm1 _) B.bP B.bM] at h
  exact h

/-- A `2 × 2` matrix `[[p, q], [q̄, p]]` with `|q| = m < p`. -/
lemma two_by_two (M : M2) (p m : ℝ) (q : ℂ) (hm : 0 < m) (hpm : m < p)
    (h00 : M 0 0 = p) (h11 : M 1 1 = p) (h01 : M 0 1 = q) (h10 : M 1 0 = star q)
    (hq : q * star q = ((m ^ 2 : ℝ) : ℂ)) :
    M.PosDef ∧ M.charpoly = (Polynomial.X - Polynomial.C ((p + m : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C ((p - m : ℝ) : ℂ)) := by
  constructor
  · set sm : ℝ := Real.sqrt m with hsm
    have hsm2 : sm * sm = m := Real.mul_self_sqrt hm.le
    have hsmpos : 0 < sm := Real.sqrt_pos.mpr hm
    set w : Fin 2 → ℂ := ![q / (sm : ℂ), (sm : ℂ)] with hw
    have hsmc : (sm : ℂ) ≠ 0 := by exact_mod_cast hsmpos.ne'
    have hsm2c : (sm : ℂ) * (sm : ℂ) = (m : ℂ) := by exact_mod_cast hsm2
    have hstar_sm : star (sm : ℂ) = (sm : ℂ) := Complex.conj_ofReal _
    have hM : M = ((p - m : ℝ) : ℂ) • (1 : M2) + vecMulVec w (star w) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, hw,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
          smul_eq_mul, star_div₀, hstar_sm] <;> simp [h00, h01, h10, h11]
      · have : q * star q / ((sm : ℂ) * (sm : ℂ)) = (m : ℂ) := by
          rw [hq, hsm2c]; push_cast; field_simp
        field_simp
        field_simp at this
        push_cast
        simp only [Complex.star_def] at this ⊢
        linear_combination (-1 : ℂ) * this
      · field_simp
      · field_simp
      · push_cast; linear_combination (-1 : ℂ) * hsm2c
    rw [hM]
    exact (Matrix.PosDef.one.smul (by exact_mod_cast sub_pos.mpr hpm)).add_posSemidef
      (posSemidef_vecMulVec_self_star w)
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, h00, h11, h01, h10, hq]
    have e : (Polynomial.X - Polynomial.C ((p + m : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((p - m : ℝ) : ℂ)) =
        Polynomial.X ^ 2 - Polynomial.C (((p + m : ℝ) : ℂ) + ((p - m : ℝ) : ℂ)) * Polynomial.X +
          Polynomial.C (((p + m : ℝ) : ℂ) * ((p - m : ℝ) : ℂ)) := by
      simp only [map_add, map_mul]; ring
    rw [e]
    congr 3
    · push_cast; ring
    · push_cast; ring

lemma chi_pos : 0 < gadgetChi := by unfold gadgetChi; exact div_pos one_pos Rpos

lemma m_lt_p : gadgetChi / Real.sqrt 3 < 1 / Real.sqrt 6 := by
  unfold gadgetChi
  have hR := Rpos; have h3 := s3pos; have h6 := s6pos
  rw [div_div, div_lt_div_iff₀ (by positivity) h6, one_mul, one_mul]
  -- √6 < R √3
  have hR2 := Rsq
  have key : (Real.sqrt 6) ^ 2 < (gadgetR * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, hR2, s3sq, s6sq]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) key

lemma star_q (a b : ℂ) (c : ℝ) : star (a * b * (c : ℂ)) = star a * star b * (c : ℂ) := by
  rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal]

lemma q_abs (hB : B.Valid) (mu : Fin 3) (sg : ℂ) (hsg : sg * star sg = 1) :
    (alpha B mu * (sg * beta B) * (gadgetChi : ℂ)) * star (alpha B mu * (sg * beta B) * (gadgetChi : ℂ)) =
      (((gadgetChi / Real.sqrt 3) ^ 2 : ℝ) : ℂ) := by
  rw [star_q, star_mul']
  have h1 := alpha_abs' B hB mu
  have h2 := beta_abs' B hB
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast s3sq
  have hne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s3ne
  push_cast
  field_simp
  linear_combination (((gadgetChi : ℂ) ^ 2 * 3) * (star sg * sg * star (beta B) * beta B)) * h1 +
    ((gadgetChi : ℂ) ^ 2 * 3 * (2 / 3) * (star sg * sg)) * h2 +
    ((gadgetChi : ℂ) ^ 2 * 3 * (2/3) * (1/2)) * hsg +
    (alpha B mu * sg * beta B * (gadgetChi : ℂ) ^ 2 * star (alpha B mu) * star sg *
      star (beta B)) * h3

lemma part5 (hB : B.Valid) (mu : Fin 3) :
    (B.MX mu).PosDef ∧ (B.MZ mu).PosDef ∧
      (B.MX mu).charpoly =
        (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 + gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 - gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) ∧
      (B.MZ mu).charpoly =
        (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 + gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 - gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) := by
  have hm : 0 < gadgetChi / Real.sqrt 3 := div_pos chi_pos s3pos
  have hX := two_by_two (B.MX mu) (1 / Real.sqrt 6) (gadgetChi / Real.sqrt 3)
    (alpha B mu * (1 * beta B) * (gadgetChi : ℂ)) hm m_lt_p (MX00 B hB mu) (MX11 B hB mu)
    (by rw [MX01 B hB mu, one_mul]) (by rw [MX10 B hB mu, star_q, one_mul])
    (q_abs B hB mu 1 (by simp))
  have hZ := two_by_two (B.MZ mu) (1 / Real.sqrt 6) (gadgetChi / Real.sqrt 3)
    (alpha B mu * ((-1) * beta B) * (gadgetChi : ℂ)) hm m_lt_p (MZ00 B hB mu) (MZ11 B hB mu)
    (by rw [MZ01 B hB mu, neg_one_mul]) (by rw [MZ10 B hB mu, star_q, neg_one_mul, star_neg])
    (q_abs B hB mu (-1) (by simp))
  exact ⟨hX.1, hZ.1, hX.2, hZ.2⟩

lemma part6 (hB : B.Valid) :
    ∑ mu : Fin 3, B.MX mu ⊗ₖ B.MZ mu =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        ((gadgetChi ^ 2 / 2 : ℝ) : ℂ) • (pauli1 1 ⊗ₖ pauli1 1 + pauli1 2 ⊗ₖ pauli1 2) := by
  have hS1 : alpha B 0 + alpha B 1 + alpha B 2 = 0 := by
    have h := sum_alpha B hB; rw [Fin.sum_univ_three] at h; exact h
  have hS2 : alpha B 0 * alpha B 0 + alpha B 1 * alpha B 1 + alpha B 2 * alpha B 2 = 0 := by
    have h := sum_alpha_sq B hB; rw [Fin.sum_univ_three] at h; exact h
  have hS3 : alpha B 0 * star (alpha B 0) + alpha B 1 * star (alpha B 1) +
      alpha B 2 * star (alpha B 2) = 2 := by
    have h := sum_alpha_abs B hB
    simp only [herm_swap _ (herm1 _) B.aP B.aM] at h
    rw [Fin.sum_univ_three] at h; exact h
  have hS1c : star (alpha B 0) + star (alpha B 1) + star (alpha B 2) = 0 := by
    have := congrArg star hS1; simpa [star_add] using this
  have hS2c : star (alpha B 0) * star (alpha B 0) + star (alpha B 1) * star (alpha B 1) +
      star (alpha B 2) * star (alpha B 2) = 0 := by
    have := congrArg star hS2; simpa [star_add, star_mul'] using this
  have hb := beta_abs' B hB
  have hp : ((1 / Real.sqrt 6 : ℝ) : ℂ) * ((1 / Real.sqrt 6 : ℝ) : ℂ) = 1 / 6 := by
    have h6 : ((Real.sqrt 6 : ℝ) : ℂ) ^ 2 = 6 := by exact_mod_cast s6sq
    have hne : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s6pos.ne'
    push_cast; field_simp; linear_combination (-1 : ℂ) * h6
  have hp' : ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ = 1 / 6 := by
    have := hp; push_cast at this; simpa [one_div] using this
  simp only [Complex.star_def] at hS3 hS1c hS2c hb
  set χ : ℂ := (gadgetChi : ℂ)
  set q : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)⁻¹
  set β := beta B
  ext ⟨s, s'⟩ ⟨t, t'⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, Fin.sum_univ_three]
  fin_cases s <;> fin_cases s' <;> fin_cases t <;> fin_cases t' <;>
    simp only [Fin.zero_eta, Fin.mk_one, MX00 B hB, MX01 B hB, MX10 B hB, MX11 B hB, MZ00 B hB,
      MZ01 B hB, MZ10 B hB, MZ11 B hB] <;>
    simp [pX, pY] <;>
    first
    | linear_combination 3 * hp'
    | linear_combination (-q * β * χ) * hS1
    | linear_combination (β * χ * q) * hS1
    | linear_combination (-(β * χ) ^ 2) * hS2
    | linear_combination (-q * (starRingEnd ℂ) β * χ) * hS1c
    | linear_combination ((starRingEnd ℂ) β * χ * q) * hS1c
    | linear_combination (-((starRingEnd ℂ) β * χ) ^ 2) * hS2c
    | linear_combination (-(β * (starRingEnd ℂ) β) * χ ^ 2) * hS3 + (-2 * χ ^ 2) * hb

end Gadget

end L8

/-- **Lemma 8** (arXiv:2610.03697v1, p. 27). For the basis choices of Eqs. (85)–(89):
1. the block Hamiltonian `h` has ground energy `−R` with a two-dimensional ground space equal to
   the code (`im P`);
2. `hP = −RP` and `h + RI ⪰ (R − r)(I − P) ⪰ I − P` (Eq. (91));
3. every `M^X_µ` and `M^Z_µ` is positive definite with eigenvalues `1/√6 ± χ/√3` (Eq. (92));
4. `Σ_{µ=x,y,z} M^X_µ ⊗ M^Z_µ = ½ I − (χ²/2)(X̄ ⊗ X̄ + Ȳ ⊗ Ȳ)` (Eq. (93)). -/
theorem solution (B : GadgetBasis) (hB : B.Valid) :
    (Module.End.eigenspace (Matrix.toLin' gadgetH) (-(gadgetR : ℂ)) =
        LinearMap.range (Matrix.toLin' B.codeProj) ∧
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' B.codeProj)) = 2 ∧
      ∀ μ ∈ spectrum ℂ gadgetH, -gadgetR ≤ μ.re) ∧
    gadgetH * B.codeProj = (-(gadgetR : ℂ)) • B.codeProj ∧
    (gadgetH + (gadgetR : ℂ) • 1 - ((gadgetR - gadgetr : ℝ) : ℂ) • (1 - B.codeProj)).PosSemidef ∧
    (((gadgetR - gadgetr : ℝ) : ℂ) • (1 - B.codeProj) - (1 - B.codeProj)).PosSemidef ∧
    (∀ mu : Fin 3,
      (B.MX mu).PosDef ∧ (B.MZ mu).PosDef ∧
      (B.MX mu).charpoly =
        (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 + gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 - gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) ∧
      (B.MZ mu).charpoly =
        (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 + gadgetChi / Real.sqrt 3 : ℝ) : ℂ)) *
          (Polynomial.X - Polynomial.C ((1 / Real.sqrt 6 - gadgetChi / Real.sqrt 3 : ℝ) : ℂ))) ∧
    ∑ mu : Fin 3, B.MX mu ⊗ₖ B.MZ mu =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) -
        ((gadgetChi ^ 2 / 2 : ℝ) : ℂ) • (pauli1 1 ⊗ₖ pauli1 1 + pauli1 2 ⊗ₖ pauli1 2) :=
  ⟨⟨L8.part1a B hB, L8.part1b B hB, L8.part1c B hB⟩, L8.part2 B hB, L8.part3 B hB, L8.part4 B hB,
    fun mu => L8.part5 B hB mu, L8.part6 B hB⟩
