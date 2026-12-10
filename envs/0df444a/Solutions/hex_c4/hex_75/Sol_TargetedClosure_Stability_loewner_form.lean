-- Prove2me | solution 1 for TargetedClosure.Stability.loewner_form
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T05:55:23.812931+00:00
-- url     : https://prove2.me/submissions/44f263cc-c3e0-4bed-83b2-077f2819a859

import Mathlib
import Definitions.hex_bc.hex_a3.Def_TargetedClosure_Stability_Model

open Matrix
open scoped ENNReal

private theorem p2m_real_psd_radius_lt {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (h : A.PosSemidef)
    (c : ℝ) (hc : 0 < c) :
    spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) < ENNReal.ofReal c ↔
      (c • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosDef := by
  classical
  let H := h.isHermitian
  let U := H.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℝ := U
  let d : Fin n → ℝ := H.eigenvalues
  let f : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    (algebraMap ℝ ℂ).mapMatrix
  have hdiag : A = V * diagonal d * star V := H.spectral_theorem
  have hV : IsUnit V := ⟨Unitary.toUnits U, rfl⟩
  have huv : V * star V = 1 := Unitary.coe_mul_star_self U
  have hvu : star V * V = 1 := Unitary.coe_star_mul_self U
  let W : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨f V, f (star V), by rw [← map_mul, huv, map_one],
      by rw [← map_mul, hvu, map_one]⟩
  have hdmap : f (diagonal d) = diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [f]
    · simp [f, hij]
  have hs : spectrum ℂ (A.map (algebraMap ℝ ℂ)) =
      Set.range (fun i => (d i : ℂ)) := by
    change spectrum ℂ (f A) = _
    rw [hdiag, map_mul, map_mul, hdmap]
    change spectrum ℂ ((W : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun i => (d i : ℂ)) * ((W⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) = _
    rw [spectrum.units_conjugate, spectrum_diagonal]
  have hnorm (i : Fin n) : (‖(d i : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal (d i) := by
    rw [Complex.nnnorm_real, ENNReal.ofReal_eq_coe_nnreal (h.eigenvalues_nonneg i)]
    congr 1
    exact NNReal.eq (Real.norm_of_nonneg (h.eigenvalues_nonneg i))
  have hrad : spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) =
      ⨆ i : Fin n, ENNReal.ofReal (d i) := by
    rw [spectralRadius, hs]
    apply le_antisymm
    · apply iSup₂_le
      intro z hz
      obtain ⟨i, rfl⟩ := hz
      rw [hnorm]
      exact le_iSup (fun i : Fin n => ENNReal.ofReal (d i)) i
    · apply iSup_le
      intro i
      rw [← hnorm]
      exact le_iSup₂_of_le (d i : ℂ) (Set.mem_range_self i) le_rfl
  let E : Matrix (Fin n) (Fin n) ℝ := diagonal (fun i => c - d i)
  have hsdiag : c • (1 : Matrix (Fin n) (Fin n) ℝ) - A = V * E * star V := by
    have hE : E = c • (1 : Matrix (Fin n) (Fin n) ℝ) - diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [E]
      · simp [E, Matrix.one_apply_ne hij, diagonal_apply_ne _ hij]
    rw [hE, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, huv, ← hdiag]
  rw [hsdiag, hV.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff, hrad]
  simp only [sub_pos]
  constructor
  · intro hh i
    apply (ENNReal.ofReal_lt_ofReal_iff hc).mp
    exact lt_of_le_of_lt (le_iSup (fun i : Fin n => ENNReal.ofReal (d i)) i) hh
  · intro hh
    cases isEmpty_or_nonempty (Fin n) with
    | inl h0 =>
      let _ := h0
      simpa using (ENNReal.ofReal_pos.mpr hc)
    | inr hn =>
      let _ := hn
      obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n => ENNReal.ofReal (d i))
      rw [← hi]
      exact (ENNReal.ofReal_lt_ofReal_iff hc).mpr (hh i)

open TargetedClosure.Stability

theorem solution {n : ℕ} (P : Params n) (hP : P.Standing)
    (x : Fin n → ℝ) (hx : IsActivity x) :
    lam1 (Nsqrt P * Tmat P * Xmat x * Lam P * (Tmat P).transpose * Nsqrt P) <
      ENNReal.ofReal (thr P) ↔
    (thr P • (Nhat P)⁻¹ - Tmat P * Xmat x * Lam P * (Tmat P).transpose).PosDef := by
  classical
  obtain ⟨hN, hτ, _, hβ, hκ, hγ, hμ, _, _, _, _, hp⟩ := hP
  let D := Nsqrt P
  let C := Tmat P * (Xmat x * Lam P) * (Tmat P).transpose
  let c := thr P
  have hc : 0 < c := by
    dsimp [c, thr]
    positivity
  have hDstar : star D = D := by
    simp [D, Nsqrt, Matrix.star_eq_conjTranspose]
  have hDu : IsUnit D := by
    apply Matrix.isUnit_diagonal.mpr
    exact Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (Real.sqrt_pos.2 (hN i)).ne')
  have hNi : (Nhat P)⁻¹ = diagonal (fun i => (P.N i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [Nhat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hN i).ne'
  have hDC : D * (Nhat P)⁻¹ * D = 1 := by
    simp only [hNi, D, Nsqrt, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    calc
      _ = (Real.sqrt (P.N i)) ^ 2 * (P.N i)⁻¹ := by ring
      _ = 1 := by rw [Real.sq_sqrt (hN i).le, mul_inv_cancel₀ (hN i).ne']
  have hXL : (Xmat x * Lam P).PosSemidef := by
    rw [Xmat, Lam, Matrix.diagonal_mul_diagonal, Matrix.posSemidef_diagonal_iff]
    intro i
    exact mul_nonneg (hx i).1 (one_div_nonneg.mpr <|
      Finset.sum_nonneg (fun k _ => mul_nonneg (hN k).le (hτ k i)))
  have hC : C.PosSemidef := by
    simpa only [C, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hXL.mul_mul_conjTranspose_same (Tmat P)
  have hDCD : (D * C * D).PosSemidef := by
    simpa only [← Matrix.star_eq_conjTranspose, hDstar] using
      hC.mul_mul_conjTranspose_same D
  have hcong : star D * (c • (Nhat P)⁻¹ - C) * D = c • (1 : Matrix (Fin n) (Fin n) ℝ) - D * C * D := by
    rw [hDstar, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hDC]
  have hv : (D * C * D) = Nsqrt P * Tmat P * Xmat x * Lam P * (Tmat P).transpose * Nsqrt P := by
    simp only [D, C, mul_assoc]
  have hv' :
      C = Tmat P * Xmat x * Lam P * (Tmat P).transpose := by simp only [C, mul_assoc]
  rw [← hv, ← hv']
  change _ ↔ (c • (Nhat P)⁻¹ - C).PosDef
  rw [← hDu.posDef_star_left_conjugate_iff, hcong]
  exact p2m_real_psd_radius_lt _ hDCD c hc
