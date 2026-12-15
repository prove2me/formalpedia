-- Prove2me | solution 1 for QubitPhaseEst.costs_through_cosine
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:30:56.147259+00:00
-- url     : https://prove2.me/submissions/31b0203a-2958-45dc-859a-b165d74c94c6

import Mathlib
import Definitions.hex_17.hex_00.Def_ShadowTomography_UpperBound_tensorPow
import Definitions.hex_76.hex_23.Def_QubitPhaseEst_blochState
import Definitions.hex_5d.hex_ac.Def_QubitPhaseEst_IsSeed
import Definitions.hex_e2.hex_59.Def_QubitPhaseEst_avgCost
import Definitions.hex_3c.hex_7c.Def_QubitPhaseEst_infidCost

open scoped Matrix ComplexOrder

section
open scoped MatrixOrder

lemma cfc_sqrt_eq {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : 0 ≤ A) :
    cfc Real.sqrt A = CFC.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc]

lemma fid2 (σ1 σ2 : Matrix (Fin 2) (Fin 2) ℂ) (h1 : σ1.PosSemidef) (h2 : σ2.PosSemidef) :
    QAlgorithms.rootFidelity σ1 σ2 ^ 2 =
      (σ1 * σ2).trace.re + 2 * Real.sqrt (σ1.det.re * σ2.det.re) := by
  unfold QAlgorithms.rootFidelity
  have hA0 : 0 ≤ CFC.sqrt σ1 := CFC.sqrt_nonneg σ1
  have hAA : CFC.sqrt σ1 * CFC.sqrt σ1 = σ1 := CFC.sqrt_mul_sqrt_self σ1 h1.nonneg
  rw [cfc_sqrt_eq σ1 h1.nonneg]
  set A := CFC.sqrt σ1 with hA
  have hM0 : 0 ≤ A * σ2 * A := by
    have := (Matrix.nonneg_iff_posSemidef.mp hA0)
    have h := h2.mul_mul_conjTranspose_same A
    rw [this.isHermitian.eq] at h
    exact h.nonneg
  rw [cfc_sqrt_eq _ hM0]
  set S := CFC.sqrt (A * σ2 * A) with hS
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg _
  have hSS : S * S = A * σ2 * A := CFC.sqrt_mul_sqrt_self _ hM0
  have hSp := Matrix.nonneg_iff_posSemidef.mp hS0
  have htr : 0 ≤ S.trace := hSp.trace_nonneg
  have hdS : 0 ≤ S.det := hSp.det_nonneg
  have hd1 : 0 ≤ σ1.det := h1.det_nonneg
  have hd2 : 0 ≤ σ2.det := h2.det_nonneg
  have hMtr : 0 ≤ (A * σ2 * A).trace := (Matrix.nonneg_iff_posSemidef.mp hM0).trace_nonneg
  rw [Complex.nonneg_iff] at htr hdS hd1 hd2 hMtr
  have hid : S.trace ^ 2 = (S * S).trace + 2 * S.det := by
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hdet : S.det ^ 2 = σ1.det * σ2.det := by
    have : (S * S).det = (A * σ2 * A).det := by rw [hSS]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul] at this
    rw [sq, this]
    have hA2 : A.det * A.det = σ1.det := by rw [← Matrix.det_mul, hAA]
    rw [← hA2]; ring
  have hMt : (A * σ2 * A).trace = (σ1 * σ2).trace := by
    rw [Matrix.trace_mul_cycle, hAA]
  have e1 := congrArg Complex.re hid
  have e2 := congrArg Complex.re hdet
  rw [hSS, hMt] at e1
  simp only [pow_two, Complex.mul_re, Complex.add_re] at e1 e2
  rw [← hMt] at e1
  have hst : S.trace.im = 0 := htr.2.symm
  have hsd : S.det.im = 0 := hdS.2.symm
  have h1d : σ1.det.im = 0 := hd1.2.symm
  have h2d : σ2.det.im = 0 := hd2.2.symm
  rw [hst] at e1
  rw [hsd, h1d, h2d] at e2
  have hsq : S.det.re = Real.sqrt (σ1.det.re * σ2.det.re) := by
    have : σ1.det.re * σ2.det.re = S.det.re ^ 2 := by nlinarith
    rw [this, Real.sqrt_sq hdS.1]
  rw [hsq.symm]
  simp at e1
  rw [hMt] at e1
  nlinarith

end

namespace QubitPhaseEst

lemma mz_eq {N : ℕ} (x : Qb N) :
    mz x = (N : ℝ) / 2 - ((Finset.univ.filter (fun k => x k ≠ 0)).card : ℝ) := by
  unfold mz
  have : ∀ k, (if x k = 0 then (1 / 2 : ℝ) else -1 / 2) = 1 / 2 - (if x k ≠ 0 then 1 else 0) := by
    intro k; by_cases h : x k = 0 <;> simp [h] <;> norm_num
  simp_rw [this]
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_boole]
  simp [div_eq_mul_inv]

lemma mz_sub_int {N : ℕ} (x y : Qb N) : ∃ n : ℤ, mz x - mz y = n := by
  refine ⟨((Finset.univ.filter (fun k => y k ≠ 0)).card : ℤ) - ((Finset.univ.filter (fun k => x k ≠ 0)).card : ℤ), ?_⟩
  rw [mz_eq x, mz_eq y]; push_cast; ring

/-- G -/
noncomputable def G {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (s : ℝ) : ℂ :=
  ∑ x, ∑ y, R x y * ξ y x * Complex.exp (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I)

lemma phase_conj_entry {N : ℕ} (φ : ℝ) (M : Matrix (Qb N) (Qb N) ℂ) (x y : Qb N) :
    (phaseShift N φ * M * (phaseShift N φ)ᴴ) x y =
      Complex.exp (-((φ : ℂ) * (mz x : ℂ)) * Complex.I) * M x y *
        Complex.exp ((φ : ℂ) * (mz y : ℂ) * Complex.I) := by
  have h : phaseShift N φ = Matrix.diagonal fun x => Complex.exp (-((φ : ℂ) * (mz x : ℂ)) * Complex.I) := rfl
  rw [h, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply]
  congr 1
  show (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma trace_phase {N : ℕ} (a b : ℝ) (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    Matrix.trace (phaseShift N a * R * (phaseShift N a)ᴴ * (phaseShift N b * ξ * (phaseShift N b)ᴴ))
      = G R ξ (b - a) := by
  unfold G
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [phase_conj_entry, phase_conj_entry]
  have : Complex.exp (((((b - a) * (mz x - mz y) : ℝ)) : ℂ) * Complex.I) =
    Complex.exp (-((a : ℂ) * (mz x : ℂ)) * Complex.I) * Complex.exp ((a : ℂ) * (mz y : ℂ) * Complex.I) *
      Complex.exp (-((b : ℂ) * (mz y : ℂ)) * Complex.I) * Complex.exp ((b : ℂ) * (mz x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [this]; ring


lemma phaseShift_zero (N : ℕ) : phaseShift N 0 = 1 := by
  unfold phaseShift; simp [Matrix.diagonal_one]

lemma trace_RUξU {N : ℕ} (s : ℝ) (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ) = G R ξ s := by
  have := trace_phase 0 s R ξ
  rw [phaseShift_zero] at this
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, sub_zero] at this
  rw [← this]; simp only [Matrix.mul_assoc, Matrix.one_mul]

lemma G_periodic {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) : Function.Periodic (G R ξ) (2 * Real.pi) := by
  intro s
  unfold G
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  obtain ⟨n, hn⟩ := mz_sub_int x y
  congr 1
  have : (((s + 2 * Real.pi) * (mz x - mz y) : ℝ) : ℂ) * Complex.I =
      (((s * (mz x - mz y) : ℝ) : ℂ) * Complex.I) + (n * (2 * Real.pi * Complex.I)) := by
    have hnC : (mz x : ℂ) - (mz y : ℂ) = n := by exact_mod_cast hn
    push_cast
    linear_combination (2 * (Real.pi:ℂ) * Complex.I) * hnC
  rw [this, Complex.exp_add]
  have h2 : Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I n
    rw [← this]
  rw [h2, mul_one]

theorem eq_5 {N : ℕ} (C : ℝ → ℝ) (hC : Continuous C) (hper : ∀ φ, C (φ + 2 * Real.pi) = C φ)
    (R ξ : Matrix (Qb N) (Qb N) ℂ) :
    avgCost C R ξ =
      (1 / (2 * Real.pi)) * ∫ φ' in (0 : ℝ)..(2 * Real.pi),
        C (-φ') * (Matrix.trace (R * phaseShift N φ' * ξ * (phaseShift N φ')ᴴ)).re := by
  set F : ℝ → ℝ := fun s => C (-s) * (G R ξ s).re with hF
  have hFper : Function.Periodic F (2 * Real.pi) := by
    intro s
    simp only [hF]
    rw [G_periodic R ξ s]
    congr 1
    have := hper (-(s + 2 * Real.pi))
    rw [← this]; congr 1; ring
  have h1 : ∀ φ : ℝ, (∫ φ' in (0 : ℝ)..(2 * Real.pi),
      C (φ - φ') * (Matrix.trace (phaseShift N φ * R * (phaseShift N φ)ᴴ *
      (phaseShift N φ' * ξ * (phaseShift N φ')ᴴ))).re) = ∫ s in (0 : ℝ)..(2 * Real.pi), F s := by
    intro φ
    have : ∀ φ' : ℝ, C (φ - φ') * (Matrix.trace (phaseShift N φ * R * (phaseShift N φ)ᴴ *
      (phaseShift N φ' * ξ * (phaseShift N φ')ᴴ))).re = F (φ' - φ) := by
      intro φ'
      rw [trace_phase]; simp only [hF]; congr 2; ring
    simp_rw [this]
    rw [intervalIntegral.integral_comp_sub_right F φ]
    have := hFper.intervalIntegral_add_eq (-φ) 0
    simp only [zero_add] at this
    rw [show 2 * Real.pi - φ = -φ + 2 * Real.pi by ring, zero_sub, this]
  unfold avgCost
  simp_rw [h1]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have : ∀ s, C (-s) * (Matrix.trace (R * phaseShift N s * ξ * (phaseShift N s)ᴴ)).re = F s := by
    intro s; rw [trace_RUξU]
  simp_rw [this]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp


lemma quad_nonneg (a1 a2 b1 b2 n0 n1 n2 : ℝ) (h : n0 ^ 2 + n1 ^ 2 + n2 ^ 2 < 1) :
    0 ≤ a1 * ((1 + n2) / 2 * a1 + (n0 / 2 * b1 - -n1 / 2 * b2)) +
        a2 * ((1 + n2) / 2 * a2 + (n0 / 2 * b2 + -n1 / 2 * b1)) +
      (b1 * (n0 / 2 * a1 - n1 / 2 * a2 + (1 - n2) / 2 * b1) +
        b2 * (n0 / 2 * a2 + n1 / 2 * a1 + (1 - n2) / 2 * b2)) := by
  set s := a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 with hs
  set w0 := 2 * (a1 * b1 + a2 * b2)
  set w1 := 2 * (a1 * b2 - a2 * b1)
  set w2 := a1 ^ 2 + a2 ^ 2 - b1 ^ 2 - b2 ^ 2
  have hww : w0 ^ 2 + w1 ^ 2 + w2 ^ 2 = s ^ 2 := by simp only [w0, w1, w2, hs]; ring
  have hs0 : 0 ≤ s := by positivity
  have hcs : (n0 * w0 + n1 * w1 + n2 * w2) ^ 2 ≤ (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (w0 ^ 2 + w1 ^ 2 + w2 ^ 2) := by
    nlinarith [sq_nonneg (n0 * w1 - n1 * w0), sq_nonneg (n0 * w2 - n2 * w0), sq_nonneg (n1 * w2 - n2 * w1)]
  have h2 : (n0 * w0 + n1 * w1 + n2 * w2) ^ 2 ≤ s ^ 2 := by
    rw [hww] at hcs
    have : 0 ≤ s ^ 2 := by positivity
    nlinarith
  have h3 := (abs_le.mp (abs_le_of_sq_le_sq h2 hs0)).1
  have : a1 * ((1 + n2) / 2 * a1 + (n0 / 2 * b1 - -n1 / 2 * b2)) +
        a2 * ((1 + n2) / 2 * a2 + (n0 / 2 * b2 + -n1 / 2 * b1)) +
      (b1 * (n0 / 2 * a1 - n1 / 2 * a2 + (1 - n2) / 2 * b1) +
        b2 * (n0 / 2 * a2 + n1 / 2 * a1 + (1 - n2) / 2 * b2)) = (s + (n0 * w0 + n1 * w1 + n2 * w2)) / 2 := by
    simp only [w0, w1, w2, hs]; ring
  rw [this]; linarith

lemma bloch_entries (n : Fin 3 → ℝ) : blochState n =
    !![((1 + n 2 : ℝ) : ℂ) / 2, ((n 0 : ℂ) - (n 1 : ℂ) * Complex.I) / 2;
       ((n 0 : ℂ) + (n 1 : ℂ) * Complex.I) / 2, ((1 - n 2 : ℝ) : ℂ) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochState, BBPSSW.Distill.pauli] <;> ring

lemma bloch_psd (n : Fin 3 → ℝ) (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1) : (blochState n).PosSemidef := by
  have hH : (blochState n).IsHermitian := by
    rw [Matrix.IsHermitian, bloch_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, Complex.ext_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  rw [bloch_entries, Complex.nonneg_iff]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Pi.star_apply]
  constructor
  · simp [Complex.add_re, Complex.mul_re, Complex.div_re]
    exact quad_nonneg _ _ _ _ _ _ _ h
  · simp [Complex.add_im, Complex.mul_im]
    ring


lemma conj_shift (φ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    oneQubitShift φ * ρ * (oneQubitShift φ)ᴴ =
      !![ρ 0 0, ρ 0 1 * Complex.exp (-(φ : ℂ) * Complex.I);
         ρ 1 0 * Complex.exp ((φ : ℂ) * Complex.I), ρ 1 1] := by
  set E := Complex.exp ((φ : ℂ) / 2 * Complex.I) with hE
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have f1 : Complex.exp (-((φ : ℂ) / 2 * Complex.I)) = E⁻¹ := by rw [hE, ← Complex.exp_neg]
  have f2 : (starRingEnd ℂ) E = E⁻¹ := by
    rw [hE, ← Complex.exp_conj, ← Complex.exp_neg]; congr 1; simp [Complex.conj_ofReal, map_div₀, map_ofNat]
  have f3 : (starRingEnd ℂ) E⁻¹ = E := by rw [map_inv₀, f2, inv_inv]
  have f4 : Complex.exp (-(φ : ℂ) * Complex.I) = E⁻¹ * E⁻¹ := by
    rw [hE, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have f5 : Complex.exp ((φ : ℂ) * Complex.I) = E * E := by
    rw [hE, ← Complex.exp_add]; congr 1; ring
  have f4' : Complex.exp (-((φ : ℂ) * Complex.I)) = E⁻¹ * E⁻¹ := by rw [← f4]; congr 1; ring
  have g1 : Complex.exp (-((φ : ℂ) / 2) * Complex.I) = E⁻¹ := by rw [← f1]; congr 1; ring
  unfold oneQubitShift
  rw [Matrix.diagonal_conjTranspose]
  rw [← hE, g1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, f1, f2, f3, f4, f4', f5, hE0] <;> field_simp


lemma exp_neg_mul_re (φ : ℝ) : (Complex.exp (-(φ : ℂ) * Complex.I)).re = Real.cos φ := by
  have : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma exp_neg_mul_im (φ : ℝ) : (Complex.exp (-(φ : ℂ) * Complex.I)).im = -Real.sin φ := by
  have : -(φ : ℂ) * Complex.I = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

lemma exp_neg2_re (φ : ℝ) : (Complex.exp (-((φ : ℂ) * Complex.I))).re = Real.cos φ := by
  rw [← neg_mul]; exact exp_neg_mul_re φ

lemma exp_neg2_im (φ : ℝ) : (Complex.exp (-((φ : ℂ) * Complex.I))).im = -Real.sin φ := by
  rw [← neg_mul]; exact exp_neg_mul_im φ

lemma tr_lemma (n : Fin 3 → ℝ) (φ : ℝ) :
    (((oneQubitShift φ * blochState n * (oneQubitShift φ)ᴴ) * blochState n).trace).re =
      ((1 + n 2) ^ 2 + (1 - n 2) ^ 2) / 4 + (n 0 ^ 2 + n 1 ^ 2) / 2 * Real.cos φ := by
  rw [conj_shift, bloch_entries]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, exp_neg2_re, exp_neg2_im, Complex.add_re, Complex.mul_re, Complex.mul_im]
  ring

lemma det_lemma (n : Fin 3 → ℝ) (φ : ℝ) :
    (oneQubitShift φ * blochState n * (oneQubitShift φ)ᴴ).det.re = (1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4 ∧
    (blochState n).det.re = (1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4 := by
  constructor
  · rw [conj_shift, bloch_entries]
    simp [Matrix.det_fin_two, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, exp_neg2_re, exp_neg2_im]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  · rw [bloch_entries]
    simp [Matrix.det_fin_two]
    ring


lemma infid_eq (n : Fin 3 → ℝ) (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1) (φ : ℝ) :
    infidCost (blochState n) φ = (n 0 ^ 2 + n 1 ^ 2) / 2 * (1 - Real.cos φ) := by
  unfold infidCost
  have hρ := bloch_psd n h
  have h1 : (oneQubitShift φ * blochState n * (oneQubitShift φ)ᴴ).PosSemidef :=
    hρ.mul_mul_conjTranspose_same (oneQubitShift φ)
  rw [fid2 _ _ h1 hρ, tr_lemma, (det_lemma n φ).1, (det_lemma n φ).2]
  have : (1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4 * ((1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4) =
      ((1 - (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) / 4) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith)]
  ring


lemma trace_tensorPow_bloch (n : Fin 3 → ℝ) (N : ℕ) :
    (ShadowTomography.UpperBound.tensorPow (blochState n) N).trace = 1 := by
  unfold Matrix.trace Matrix.diag ShadowTomography.UpperBound.tensorPow
  have h : ∑ i : Fin 2, blochState n i i = 1 := by
    simp [Fin.sum_univ_two, blochState, BBPSSW.Distill.pauli]; ring
  have := Finset.prod_univ_sum (fun (_ : Fin N) => (Finset.univ : Finset (Fin 2))) (fun k i => blochState n i i)
  simp only [Fintype.piFinset_univ] at this
  rw [← this]
  simp [h]


lemma G_cont {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) : Continuous (G R ξ) := by
  unfold G
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_
  fun_prop

lemma M_cont {N : ℕ} (ξ : Matrix (Qb N) (Qb N) ℂ) (x y : Qb N) :
    Continuous fun s : ℝ => (phaseShift N s * ξ * (phaseShift N s)ᴴ) x y := by
  simp_rw [phase_conj_entry]
  fun_prop

lemma int_sum2 {N : ℕ} (f : Qb N → Qb N → ℝ → ℂ) (hf : ∀ x y, Continuous (f x y)) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), ∑ x, ∑ y, f x y s = ∑ x, ∑ y, ∫ s in (0 : ℝ)..(2 * Real.pi), f x y s := by
  have hI1 : ∀ x, IntervalIntegrable (fun s => ∑ y, f x y s) MeasureTheory.volume 0 (2 * Real.pi) := fun x =>
    (continuous_finset_sum _ (fun y _ => hf x y)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum (fun x _ => hI1 x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun y _ => (hf x y).intervalIntegrable _ _)]

lemma int_G {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ s in (0 : ℝ)..(2 * Real.pi), G R ξ s = R.trace := by
  have hG : ∀ s : ℝ, G R ξ s = ∑ x, ∑ y, R x y * (phaseShift N s * ξ * (phaseShift N s)ᴴ) y x := by
    intro s
    rw [← trace_RUξU]
    have : R * phaseShift N s * ξ * (phaseShift N s)ᴴ = R * (phaseShift N s * ξ * (phaseShift N s)ᴴ) := by
      simp only [Matrix.mul_assoc]
    rw [this]
    generalize phaseShift N s * ξ * (phaseShift N s)ᴴ = M
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hint : ∀ x y : Qb N, IntervalIntegrable (fun s : ℝ => R x y * (phaseShift N s * ξ * (phaseShift N s)ᴴ) y x)
      MeasureTheory.volume 0 (2 * Real.pi) := fun x y =>
    (continuous_const.mul (M_cont ξ y x)).intervalIntegrable _ _
  simp_rw [hG]
  rw [int_sum2 (fun x y s => R x y * (phaseShift N s * ξ * (phaseShift N s)ᴴ) y x)
    (fun x y => continuous_const.mul (M_cont ξ y x))]
  rw [Finset.mul_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  have : ∀ y, (1 / (2 * (Real.pi : ℂ))) * ∫ s in (0 : ℝ)..(2 * Real.pi), R x y * (phaseShift N s * ξ * (phaseShift N s)ᴴ) y x
      = R x y * (1 : Matrix (Qb N) (Qb N) ℂ) y x := by
    intro y
    rw [intervalIntegral.integral_const_mul, ← hξ.2 y x]; ring
  simp_rw [this]
  simp [Matrix.one_apply]

lemma avg_const {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) (hR : R.trace = 1) :
    (1 / (2 * Real.pi)) * ∫ s in (0 : ℝ)..(2 * Real.pi), (G R ξ s).re = 1 := by
  have h := int_G R ξ hξ
  rw [hR] at h
  have := intervalIntegral.intervalIntegral_re (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi)
      (f := G R ξ) ((G_cont R ξ).intervalIntegrable _ _)
  simp only [RCLike.re_to_complex] at this
  rw [this]
  have h2 := congrArg Complex.re h
  have e : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul] at h2
  simpa using h2

lemma cost_cos {N : ℕ} (R ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) (hR : R.trace = 1) (a : ℝ) :
    avgCost (fun φ => a * (1 - Real.cos φ)) R ξ = a * (1 - avgCost Real.cos R ξ) := by
  have hc := avg_const R ξ hξ hR
  rw [eq_5 (fun φ => a * (1 - Real.cos φ)) (by fun_prop)
      (fun φ => by simp [Real.cos_add_two_pi]) R ξ,
    eq_5 Real.cos Real.continuous_cos (fun φ => Real.cos_add_two_pi φ) R ξ]
  simp_rw [trace_RUξU]
  have hcont : Continuous fun s => (G R ξ s).re := Complex.continuous_re.comp (G_cont R ξ)
  have e : ∀ s : ℝ, a * (1 - Real.cos (-s)) * (G R ξ s).re =
      a * (G R ξ s).re - a * (Real.cos (-s) * (G R ξ s).re) := by intro s; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub ((hcont.const_mul a).intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linear_combination a * hc


theorem costs_through_cosine {N : ℕ} (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1)
    (ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) :
    avgCost vCost (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ =
        2 * (1 - avgCost Real.cos (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ) ∧
      avgCost (infidCost (blochState n)) (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ =
        (n 0 ^ 2 + n 1 ^ 2) / 2 * (1 - avgCost Real.cos (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ) := by
  have hR := trace_tensorPow_bloch n N
  constructor
  · have : vCost = fun φ => 2 * (1 - Real.cos φ) := by
      funext φ
      unfold vCost
      have h2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        have h3 := Real.sin_sq_add_cos_sq (φ / 2)
        have h4 : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
          rw [← Real.cos_two_mul]; congr 1; ring
        nlinarith
      rw [h2]; ring
    rw [this]
    exact cost_cos _ ξ hξ hR 2
  · have : infidCost (blochState n) = fun φ => (n 0 ^ 2 + n 1 ^ 2) / 2 * (1 - Real.cos φ) := by
      funext φ; exact infid_eq n hn φ
    rw [this]
    exact cost_cos _ ξ hξ hR _

end QubitPhaseEst

open QubitPhaseEst

theorem solution {N : ℕ} (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 < 1)
    (ξ : Matrix (Qb N) (Qb N) ℂ) (hξ : IsSeed ξ) :
    avgCost vCost (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ =
        2 * (1 - avgCost Real.cos (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ) ∧
      avgCost (infidCost (blochState n)) (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ =
        (n 0 ^ 2 + n 1 ^ 2) / 2 * (1 - avgCost Real.cos (ShadowTomography.UpperBound.tensorPow (blochState n) N) ξ) :=
  QubitPhaseEst.costs_through_cosine n hn ξ hξ
