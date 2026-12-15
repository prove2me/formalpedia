-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P16.proposition12_nonmonogamous
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:19:16.976271+00:00
-- url     : https://prove2.me/submissions/03c6b149-e7b3-42f4-be22-f7fbd509c116

import Definitions.hex_61.hex_88.Def_QAlgorithms_Papers_Independent_Extend50_P16

noncomputable section

open QAlgorithms Filter
open QAlgorithms.Papers.Independent.Extend50.P16
open QAlgorithms.Papers.Independent.Dependency50.P32 (partialTranspose)
open QAlgorithms.Papers.Independent.Dependency50.P41 (maximallyEntangled)
open QAlgorithms.Papers.Independent.Information100.P80 (groupedPower)
open scoped Matrix ComplexConjugate ComplexOrder ENNReal

attribute [local instance] Classical.propDecidable Classical.decEq

abbrev Q := Fin 2 × Fin 2

def R1 {I : Type*} (v : I → ℂ) : Matrix I I ℂ := Matrix.vecMulVec v (star v)

lemma R1_psd {I : Type*} [Fintype I] (v : I → ℂ) : (R1 v).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star v

lemma psd_smul {I : Type*} [Fintype I] {M : Matrix I I ℂ} (h : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := h.smul (by exact_mod_cast hc)

lemma s2inv : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  simp

lemma logTwoReal_of_pos {x : ℝ} (hx : 0 < x) :
    logTwoReal x = ((Real.log x / Real.log 2 : ℝ) : EReal) := by
  unfold logTwoReal extendedLogTwo
  rw [ENNReal.log_ofReal_of_pos hx, div_eq_mul_inv, EReal.coe_mul]

lemma extLog_mono : Monotone extendedLogTwo := by
  intro a b h
  unfold extendedLogTwo
  exact mul_le_mul_of_nonneg_right (ENNReal.log_monotone h)
    (by exact_mod_cast (inv_nonneg.mpr (Real.log_nonneg (by norm_num))))

lemma logTwoReal_mono {x y : ℝ} (h : x ≤ y) : logTwoReal x ≤ logTwoReal y :=
  extLog_mono (ENNReal.ofReal_le_ofReal h)

lemma kappa_eq {A B : Type*} [Fintype A] [Fintype B] (rho S0 : BipMat A B) (c : ℝ)
    (h0 : KappaFeasible rho S0) (hc : S0.trace.re = c)
    (hlow : ∀ S, KappaFeasible rho S → c ≤ S.trace.re) :
    kappaEntanglement rho = logTwoReal c := by
  unfold kappaEntanglement
  apply le_antisymm
  · exact sInf_le ⟨S0, h0, by rw [hc]⟩
  · apply le_sInf
    rintro v ⟨S, hS, rfl⟩
    exact logTwoReal_mono (hlow S hS)

lemma quad_nonneg {I : Type*} [Fintype I] {M : Matrix I I ℂ} (h : M.PosSemidef) (v : I → ℂ) :
    0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := by
  have := h.dotProduct_mulVec_nonneg v
  exact (Complex.nonneg_iff.mp this).1

section
open scoped MatrixOrder
lemma traceNorm_eq {I : Type*} [Fintype I] [DecidableEq I] (X R : Matrix I I ℂ)
    (hR : R.PosSemidef) (h : R * R = Xᴴ * X) : traceNorm X = R.trace.re := by
  unfold traceNorm
  have h0 : 0 ≤ Xᴴ * X := Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self X)
  have hR0 : 0 ≤ R := Matrix.nonneg_iff_posSemidef.mpr hR
  rw [← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt _ h0, CFC.sqrt_unique h hR0]
end

def e (i : Q) : Q → ℂ := fun p => if p = i then 1 else 0
def wp : Q → ℂ := fun p => if p = (0,1) ∨ p = (1,0) then 1 else 0
def wm : Q → ℂ := fun p => if p = (0,1) then 1 else if p = (1,0) then -1 else 0

lemma tr_Q (S : Matrix Q Q ℂ) : S.trace.re =
    (S (0,0) (0,0)).re + (S (0,1) (0,1)).re + (S (1,0) (1,0)).re + (S (1,1) (1,1)).re := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

lemma tr_Q' (S : Matrix Q Q ℂ) : S.trace =
    S (0,0) (0,0) + S (0,1) (0,1) + S (1,0) (1,0) + S (1,1) (1,1) := by
  simp [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two]; ring


lemma t_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; simp

lemma t_mul : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← sq, t_sq]

lemma r_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

abbrev T : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

def vq (x y z w : ℂ) : Q → ℂ := fun p =>
  if p = (0,0) then x else if p = (0,1) then y else if p = (1,0) then z else if p = (1,1) then w else 0

lemma AB_eq : monogamyAB = fun p q =>
    if p = (0,0) ∧ q = (0,0) then (1/4 : ℂ)
    else if p = (1,1) ∧ q = (1,1) then 1/2
    else if p = (0,1) ∧ q = (0,1) then 1/4
    else if (p = (0,0) ∧ q = (1,1)) ∨ (p = (1,1) ∧ q = (0,0)) then T / 4
    else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [monogamyAB, monogamyWhole, pureDensity, monogamyVector, Fin.sum_univ_two, map_ofNat] <;>
    ring_nf <;> simp [t_sq] <;> norm_num

def RAB : BipMat (Fin 2) (Fin 2) := fun p q =>
    if p = (0,0) ∧ q = (0,0) then (1/4 : ℂ)
    else if p = (1,1) ∧ q = (1,1) then 1/2
    else if p = (0,1) ∧ q = (0,1) then 5/12
    else if p = (1,0) ∧ q = (1,0) then 1/3
    else if (p = (0,1) ∧ q = (1,0)) ∨ (p = (1,0) ∧ q = (0,1)) then T / 12
    else 0

def SAB : BipMat (Fin 2) (Fin 2) := fun p q =>
    if p = (0,0) ∧ q = (0,0) then (1/4 : ℂ)
    else if p = (1,1) ∧ q = (1,1) then 1/2
    else if p = (0,1) ∧ q = (0,1) then 5/12
    else if p = (1,0) ∧ q = (1,0) then 1/3
    else if (p = (0,0) ∧ q = (1,1)) ∨ (p = (1,1) ∧ q = (0,0)) then T / 12
    else 0

lemma AB_psd : monogamyAB.PosSemidef := by
  have : monogamyAB = (1/4 : ℝ) • R1 (vq 0 1 0 0) + (1/4 : ℝ) • R1 (vq 1 0 0 T) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AB_eq, RAB, SAB, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
  rw [this]
  exact ((R1_psd _).smul (by norm_num)).add ((R1_psd _).smul (by norm_num))

lemma RAB_psd : RAB.PosSemidef := by
  have : RAB = (1/12 : ℝ) • R1 (vq 0 T 1 0) + (1/4 : ℝ) • R1 (vq 0 1 0 0) + (1/4 : ℝ) • R1 (vq 0 0 1 0)
      + (1/4 : ℝ) • R1 (vq 1 0 0 0) + (1/2 : ℝ) • R1 (vq 0 0 0 1) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AB_eq, RAB, SAB, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
  rw [this]
  exact (((((R1_psd _).smul (by norm_num)).add ((R1_psd _).smul (by norm_num))).add
    ((R1_psd _).smul (by norm_num))).add ((R1_psd _).smul (by norm_num))).add ((R1_psd _).smul (by norm_num))

lemma SAB_psd : SAB.PosSemidef := by
  have : SAB = (1/12 : ℝ) • R1 (vq 1 0 0 T) + (1/6 : ℝ) • R1 (vq 1 0 0 0) + (1/3 : ℝ) • R1 (vq 0 0 0 1)
      + (5/12 : ℝ) • R1 (vq 0 1 0 0) + (1/3 : ℝ) • R1 (vq 0 0 1 0) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AB_eq, RAB, SAB, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
  rw [this]
  exact (((((R1_psd _).smul (by norm_num)).add ((R1_psd _).smul (by norm_num))).add
    ((R1_psd _).smul (by norm_num))).add ((R1_psd _).smul (by norm_num))).add ((R1_psd _).smul (by norm_num))

lemma AB_feas : KappaFeasible monogamyAB SAB := by
  refine ⟨SAB_psd, ?_, ?_⟩
  · unfold LoewnerLE
    have : partialTranspose monogamyAB - -partialTranspose SAB =
        (1/2 : ℝ) • R1 (vq 1 0 0 0) + R1 (vq 0 0 0 1) + (1/3 : ℝ) • R1 (vq 0 T 1 0) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AB_eq, RAB, SAB, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
    rw [this]
    exact (((R1_psd _).smul (by norm_num)).add (R1_psd _)).add ((R1_psd _).smul (by norm_num))
  · unfold LoewnerLE
    have : partialTranspose SAB - partialTranspose monogamyAB = (1/6 : ℝ) • R1 (vq 0 1 (-T) 0) := by
      (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AB_eq, RAB, SAB, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
    rw [this]
    exact (R1_psd _).smul (by norm_num)

lemma AB_low (S : BipMat (Fin 2) (Fin 2)) (hS : KappaFeasible monogamyAB S) :
    3/2 ≤ S.trace.re := by
  obtain ⟨_, h1, h2⟩ := hS
  unfold LoewnerLE at h1 h2
  have a1 := quad_nonneg h2 (vq 1 0 0 0)
  have a2 := quad_nonneg h2 (vq 0 0 0 1)
  have a3 := quad_nonneg h2 (vq 0 T 1 0)
  have a4 := quad_nonneg h1 (vq 0 1 (-T) 0)
  simp [vq, AB_eq, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    partialTranspose, Complex.conj_ofReal] at a1 a2 a3 a4
  rw [tr_Q]
  ring_nf at a1 a2 a3 a4
  simp [t_sq, r_mul] at a1 a2 a3 a4
  norm_num at a1 a2 a3 a4
  linarith

lemma kappa_AB : kappaEntanglement monogamyAB = logTwoReal (3/2) :=
  kappa_eq monogamyAB SAB (3/2) AB_feas (by rw [tr_Q']; simp [SAB]; norm_num) AB_low

lemma ln_AB : bipartiteLogNegativity monogamyAB = logTwoReal (3/2) := by
  unfold bipartiteLogNegativity
  convert_to logTwoReal RAB.trace.re = _ using 2
  · convert traceNorm_eq (partialTranspose monogamyAB) RAB RAB_psd (by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AB_eq, RAB, SAB, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num))
  rw [show RAB.trace.re = 3/2 by rw [tr_Q']; simp [RAB]; norm_num]

lemma dens_AB : IsDensityMatrix monogamyAB :=
  ⟨AB_psd, by rw [tr_Q', AB_eq]; norm_num⟩


lemma AC_eq : monogamyAC = fun p q =>
    if p = (0,0) ∧ q = (0,0) then (1/4 : ℂ)
    else if p = (0,1) ∧ q = (0,1) then 1/4
    else if p = (1,0) ∧ q = (1,0) then 1/2
    else if (p = (0,1) ∧ q = (1,0)) ∨ (p = (1,0) ∧ q = (0,1)) then T / 4
    else 0 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [monogamyAC, monogamyWhole, pureDensity, monogamyVector, Fin.sum_univ_two, map_ofNat] <;>
    ring_nf <;> simp [t_sq] <;> norm_num

def RAC : BipMat (Fin 2) (Fin 2) := fun p q =>
    if p = (0,1) ∧ q = (0,1) then (1/4 : ℂ)
    else if p = (1,0) ∧ q = (1,0) then 1/2
    else if p = (0,0) ∧ q = (0,0) then 5/12
    else if p = (1,1) ∧ q = (1,1) then 1/3
    else if (p = (0,0) ∧ q = (1,1)) ∨ (p = (1,1) ∧ q = (0,0)) then T / 12
    else 0

def SAC : BipMat (Fin 2) (Fin 2) := fun p q =>
    if p = (0,1) ∧ q = (0,1) then (1/4 : ℂ)
    else if p = (1,0) ∧ q = (1,0) then 1/2
    else if p = (0,0) ∧ q = (0,0) then 5/12
    else if p = (1,1) ∧ q = (1,1) then 1/3
    else if (p = (0,1) ∧ q = (1,0)) ∨ (p = (1,0) ∧ q = (0,1)) then T / 12
    else 0

lemma AC_psd : monogamyAC.PosSemidef := by
  have : monogamyAC = (1/4 : ℝ) • R1 (vq 1 0 0 0) + (1/4 : ℝ) • R1 (vq 0 1 T 0) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AC_eq, RAC, SAC, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
  rw [this]
  exact ((R1_psd _).smul (by norm_num)).add ((R1_psd _).smul (by norm_num))

lemma RAC_psd : RAC.PosSemidef := by
  have : RAC = (1/12 : ℝ) • R1 (vq T 0 0 1) + (1/4 : ℝ) • R1 (vq 1 0 0 0) + (1/4 : ℝ) • R1 (vq 0 0 0 1)
      + (1/4 : ℝ) • R1 (vq 0 1 0 0) + (1/2 : ℝ) • R1 (vq 0 0 1 0) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AC_eq, RAC, SAC, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
  rw [this]
  exact (((((R1_psd _).smul (by norm_num)).add ((R1_psd _).smul (by norm_num))).add
    ((R1_psd _).smul (by norm_num))).add ((R1_psd _).smul (by norm_num))).add ((R1_psd _).smul (by norm_num))

lemma SAC_psd : SAC.PosSemidef := by
  have : SAC = (1/12 : ℝ) • R1 (vq 0 1 T 0) + (1/6 : ℝ) • R1 (vq 0 1 0 0) + (1/3 : ℝ) • R1 (vq 0 0 1 0)
      + (5/12 : ℝ) • R1 (vq 1 0 0 0) + (1/3 : ℝ) • R1 (vq 0 0 0 1) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AC_eq, RAC, SAC, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
  rw [this]
  exact (((((R1_psd _).smul (by norm_num)).add ((R1_psd _).smul (by norm_num))).add
    ((R1_psd _).smul (by norm_num))).add ((R1_psd _).smul (by norm_num))).add ((R1_psd _).smul (by norm_num))

lemma AC_feas : KappaFeasible monogamyAC SAC := by
  refine ⟨SAC_psd, ?_, ?_⟩
  · unfold LoewnerLE
    have : partialTranspose monogamyAC - -partialTranspose SAC =
        (1/2 : ℝ) • R1 (vq 0 1 0 0) + R1 (vq 0 0 1 0) + (1/3 : ℝ) • R1 (vq T 0 0 1) := by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AC_eq, RAC, SAC, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
    rw [this]
    exact (((R1_psd _).smul (by norm_num)).add (R1_psd _)).add ((R1_psd _).smul (by norm_num))
  · unfold LoewnerLE
    have : partialTranspose SAC - partialTranspose monogamyAC = (1/6 : ℝ) • R1 (vq 1 0 0 (-T)) := by
      (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AC_eq, RAC, SAC, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
    rw [this]
    exact (R1_psd _).smul (by norm_num)

lemma AC_low (S : BipMat (Fin 2) (Fin 2)) (hS : KappaFeasible monogamyAC S) :
    3/2 ≤ S.trace.re := by
  obtain ⟨_, h1, h2⟩ := hS
  unfold LoewnerLE at h1 h2
  have a1 := quad_nonneg h2 (vq 0 1 0 0)
  have a2 := quad_nonneg h2 (vq 0 0 1 0)
  have a3 := quad_nonneg h2 (vq T 0 0 1)
  have a4 := quad_nonneg h1 (vq 1 0 0 (-T))
  simp [vq, AC_eq, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    partialTranspose, Complex.conj_ofReal] at a1 a2 a3 a4
  rw [tr_Q]
  ring_nf at a1 a2 a3 a4
  simp [t_sq, r_mul] at a1 a2 a3 a4
  norm_num at a1 a2 a3 a4
  linarith

lemma kappa_AC : kappaEntanglement monogamyAC = logTwoReal (3/2) :=
  kappa_eq monogamyAC SAC (3/2) AC_feas (by rw [tr_Q']; simp [SAC]; norm_num) AC_low

lemma ln_AC : bipartiteLogNegativity monogamyAC = logTwoReal (3/2) := by
  unfold bipartiteLogNegativity
  convert_to logTwoReal RAC.trace.re = _ using 2
  · convert traceNorm_eq (partialTranspose monogamyAC) RAC RAC_psd (by (ext ⟨a, b⟩ ⟨c, d⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [AC_eq, RAC, SAC, R1, vq, Matrix.vecMulVec, partialTranspose, Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num))
  rw [show RAC.trace.re = 3/2 by rw [tr_Q']; simp [RAC]; norm_num]

lemma dens_AC : IsDensityMatrix monogamyAC :=
  ⟨AC_psd, by rw [tr_Q', AC_eq]; norm_num⟩


abbrev W := Fin 2 × (Fin 2 × Fin 2)

def vw (x0 x1 x2 x3 y0 y1 y2 y3 : ℂ) : W → ℂ := fun p =>
  if p.1 = 0 then vq x0 x1 x2 x3 p.2 else vq y0 y1 y2 y3 p.2

def psiV : W → ℂ := vw (1/2) 0 0 (1/2) 0 0 (T/2) 0

lemma W_eq : monogamyWhole = R1 psiV := by
  ext p q
  simp [monogamyWhole, pureDensity, R1, Matrix.vecMulVec, psiV, vw, vq, monogamyVector]
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [map_ofNat, Complex.conj_ofReal] <;> ring_nf

def SW : BipMat (Fin 2) (Fin 2 × Fin 2) := fun p q =>
  if p.1 = q.1 then
    (if (p.2 = (0,0) ∨ p.2 = (1,1)) ∧ (q.2 = (0,0) ∨ q.2 = (1,1)) then (1/4 : ℂ)
     else if p.2 = (1,0) ∧ q.2 = (1,0) then 1/2 else 0)
  else 0

lemma tr_W (S : Matrix W W ℂ) : S.trace.re = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
    (S (a,(b,c)) (a,(b,c))).re := by
  simp [Matrix.trace, Fintype.sum_prod_type]

lemma W_psd : monogamyWhole.PosSemidef := by
  rw [W_eq]; exact R1_psd _

lemma SW_psd : SW.PosSemidef := by
  have : SW = (1/4 : ℝ) • R1 (vw 1 0 0 1 0 0 0 0) + (1/2 : ℝ) • R1 (vw 0 0 1 0 0 0 0 0)
      + (1/4 : ℝ) • R1 (vw 0 0 0 0 1 0 0 1) + (1/2 : ℝ) • R1 (vw 0 0 0 0 0 0 1 0) := by (ext ⟨a, b, c⟩ ⟨d, e, f⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [W_eq, psiV, SW, R1, vw, vq, Matrix.vecMulVec, partialTranspose, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
  rw [this]
  exact ((((R1_psd _).smul (by norm_num)).add ((R1_psd _).smul (by norm_num))).add
    ((R1_psd _).smul (by norm_num))).add ((R1_psd _).smul (by norm_num))

set_option maxHeartbeats 4000000 in
lemma W_feas : KappaFeasible monogamyWhole SW := by
  refine ⟨SW_psd, ?_, ?_⟩
  · unfold LoewnerLE
    have : partialTranspose monogamyWhole - -partialTranspose SW =
        R1 (vw (T/2) 0 0 (T/2) 0 0 0 0) + R1 (vw 0 0 0 0 0 0 1 0)
          + (1/2 : ℝ) • R1 (vw 0 0 1 0 (T/2) 0 0 (T/2)) := by (ext ⟨a, b, c⟩ ⟨d, e, f⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [W_eq, psiV, SW, R1, vw, vq, Matrix.vecMulVec, partialTranspose, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
    rw [this]
    exact ((R1_psd _).add (R1_psd _)).add ((R1_psd _).smul (by norm_num))
  · unfold LoewnerLE
    have : partialTranspose SW - partialTranspose monogamyWhole =
        (1/2 : ℝ) • R1 (vw 0 0 1 0 (-T/2) 0 0 (-T/2)) := by (ext ⟨a, b, c⟩ ⟨d, e, f⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.conjTranspose_apply] <;> simp [W_eq, psiV, SW, R1, vw, vq, Matrix.vecMulVec, partialTranspose, map_ofNat, Complex.conj_ofReal] <;> ring_nf <;> simp [t_sq] <;> norm_num)
    rw [this]
    exact (R1_psd _).smul (by norm_num)

lemma W_low (S : BipMat (Fin 2) (Fin 2 × Fin 2)) (hS : KappaFeasible monogamyWhole S) :
    2 ≤ S.trace.re := by
  obtain ⟨_, h1, h2⟩ := hS
  unfold LoewnerLE at h1 h2
  have a1 := quad_nonneg h2 (vw 1 0 0 1 0 0 0 0)
  have a2 := quad_nonneg h2 (vw 0 0 0 0 0 0 1 0)
  have a3 := quad_nonneg h2 (vw 0 0 T 0 1 0 0 1)
  have a4 := quad_nonneg h1 (vw 0 0 T 0 (-1) 0 0 (-1))
  have a5 := quad_nonneg h2 (vw 1 0 0 (-1) 0 0 0 0)
  have a6 := quad_nonneg h2 (vw 0 0 0 0 1 0 0 (-1))
  have a7 := quad_nonneg h2 (vw 0 1 0 0 0 0 0 0)
  have a8 := quad_nonneg h2 (vw 0 0 0 0 0 1 0 0)
  rw [W_eq] at a1 a2 a3 a4 a5 a6 a7 a8
  simp [vw, vq, psiV, R1, Matrix.vecMulVec, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
    Fin.sum_univ_two, partialTranspose, Complex.conj_ofReal, map_ofNat] at a1 a2 a3 a4 a5 a6 a7 a8
  rw [tr_W]
  simp only [Fin.sum_univ_two]
  ring_nf at a1 a2 a3 a4 a5 a6 a7 a8
  simp [t_sq, r_mul] at a1 a2 a3 a4 a5 a6 a7 a8
  norm_num at a1 a2 a3 a4 a5 a6 a7 a8
  linarith

lemma kappa_W : kappaEntanglement monogamyWhole = 1 := by
  rw [kappa_eq monogamyWhole SW 2 W_feas (by rw [tr_W]; simp [SW, Fin.sum_univ_two]; norm_num) W_low,
    logTwoReal_of_pos (by norm_num), div_self (by positivity)]
  rfl

lemma dens_W : IsDensityMatrix monogamyWhole := by
  refine ⟨W_psd, ?_⟩
  rw [W_eq]
  simp [Matrix.trace, Fintype.sum_prod_type, R1, Matrix.vecMulVec, psiV, vw, vq,
    Complex.conj_ofReal, map_ofNat]
  ring_nf
  simp [t_sq]
  norm_num


lemma strict12 : (1 : EReal) < logTwoReal (3 / 2) + logTwoReal (3 / 2) := by
  rw [logTwoReal_of_pos (by norm_num), ← EReal.coe_add]
  have h : (1 : EReal) = ((1 : ℝ) : EReal) := rfl
  rw [h, EReal.coe_lt_coe_iff]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← add_div, lt_div_iff₀ h2]
  have : Real.log 2 < 2 * Real.log (3/2) := by
    rw [← Real.log_rpow (by norm_num)]
    apply Real.log_lt_log (by norm_num)
    norm_num
  linarith

theorem solution :
    IsDensityMatrix monogamyWhole ∧ IsDensityMatrix monogamyAB ∧
    IsDensityMatrix monogamyAC ∧
    kappaEntanglement monogamyWhole = 1 ∧
    kappaEntanglement monogamyAB = logTwoReal (3 / 2) ∧
    kappaEntanglement monogamyAC = logTwoReal (3 / 2) ∧
    bipartiteLogNegativity monogamyAB = logTwoReal (3 / 2) ∧
    bipartiteLogNegativity monogamyAC = logTwoReal (3 / 2) ∧
    kappaEntanglement monogamyWhole < kappaEntanglement monogamyAB + kappaEntanglement monogamyAC := by
  refine ⟨dens_W, dens_AB, dens_AC, kappa_W, kappa_AB, kappa_AC, ln_AB, ln_AC, ?_⟩
  rw [kappa_W, kappa_AB, kappa_AC]
  exact strict12

end
