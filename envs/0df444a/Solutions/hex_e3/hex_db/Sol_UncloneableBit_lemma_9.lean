-- Prove2me | solution 1 for UncloneableBit.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:53:01.800027+00:00
-- url     : https://prove2.me/submissions/282c49f3-15bf-4b09-812f-9c907c39b812

import Mathlib
import Definitions.hex_bf.hex_90.Def_UncloneableBit_Quantum

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory QAdvFew.PoQOracle.Supplement

open UncloneableBit
private lemma scalar9' (θ : ℝ) (h1 : -Real.pi ≤ θ) (h2 : θ ≤ Real.pi) :
    0 ≤ |θ| - ‖Complex.exp (Complex.I * θ) - 1‖ ∧
      |θ| - ‖Complex.exp (Complex.I * θ) - 1‖ ≤
        Real.pi ^ 2 / 16 * ‖Complex.exp (Complex.I * θ) - 1‖ ^ 2 := by
  set x := |θ| / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have habs : |θ| ≤ Real.pi := abs_le.2 ⟨h1, h2⟩
  have hxπ : x ≤ Real.pi / 2 := by rw [hx]; linarith
  have hθx : |θ| = 2 * x := by rw [hx]; ring
  have hsin0 : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_pos])
  have hs : ‖Complex.exp (Complex.I * θ) - 1‖ = 2 * Real.sin x := by
    have hcos : Real.cos θ = 1 - 2 * Real.sin x ^ 2 := by
      rw [← Real.cos_abs θ, hθx, Real.cos_two_mul]
      have := Real.sin_sq_add_cos_sq x
      linarith
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      linarith
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have e : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1) =
        ⟨Real.cos θ - 1, Real.sin θ⟩ := by
      apply Complex.ext <;> simp only [Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im] <;> ring
    rw [e, Complex.norm_def, Complex.normSq_mk]
    have e2 : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        (2 * Real.sin x) ^ 2 := by
      have : Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 := by rw [← sq]; exact hsin2
      rw [this, hcos]
      ring
    rw [e2, Real.sqrt_sq (by positivity)]
  rw [hs, hθx]
  have hsinle : Real.sin x ≤ x := Real.sin_le hx0
  have hcube : x - x ^ 3 / 6 ≤ Real.sin x := Real.sin_ge_sub_cube hx0
  have hjordan : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx0 hxπ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi3 : Real.pi ≤ 4 := Real.pi_le_four
  constructor
  · linarith
  · -- 2x − 2 sin x ≤ x³/3 ≤ x² ≤ (π²/4) sin² x
    have h1' : 2 * x - 2 * Real.sin x ≤ x ^ 3 / 3 := by linarith
    have h2' : x ^ 3 / 3 ≤ x ^ 2 := by
      have : x ≤ 3 := by linarith
      nlinarith [sq_nonneg x]
    have h3' : x ≤ Real.pi / 2 * Real.sin x := by
      have := mul_le_mul_of_nonneg_left hjordan (by positivity : (0:ℝ) ≤ Real.pi / 2)
      calc x = Real.pi / 2 * (2 / Real.pi * x) := by field_simp
        _ ≤ Real.pi / 2 * Real.sin x := this
    have h4' : x ^ 2 ≤ (Real.pi / 2 * Real.sin x) ^ 2 := pow_le_pow_left₀ hx0 h3' 2
    calc 2 * x - 2 * Real.sin x ≤ x ^ 2 := le_trans h1' h2'
      _ ≤ (Real.pi / 2 * Real.sin x) ^ 2 := h4'
      _ = Real.pi ^ 2 / 16 * (2 * Real.sin x) ^ 2 := by ring

private lemma frob_eq' {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    (Aᴴ * A).trace.re = ∑ j, ∑ i, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast


private lemma frobN_conj' {d : ℕ} (U A : Matrix (Fin d) (Fin d) ℂ) (hU1 : star U * U = 1) :
    frobN (U * A * star U) = frobN A := by
  unfold frobN
  congr 3
  rw [Matrix.star_eq_conjTranspose] at hU1 ⊢
  have e : (U * A * Uᴴ)ᴴ * (U * A * Uᴴ) = U * (Aᴴ * A) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
  rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

private lemma frobN_diag' {d : ℕ} (w : Fin d → ℂ) :
    frobN (diagonal w) = Real.sqrt ((∑ j, ‖w j‖ ^ 2) / d) := by
  unfold frobN
  rw [frob_eq', Fintype.card_fin]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Matrix.diagonal_apply_ne _ hij]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma sum_sq_le_sq_sum' {d : ℕ} (f : Fin d → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ j, f j ^ 2 ≤ (∑ j, f j) ^ 2 := by
  rw [sq (∑ j, f j), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hf i) (Finset.mem_univ j))
    (hf j)

/-- Lemma 9, arXiv:2603.08916v2, p. 9: let `H ∈ M_d` be Hermitian with `−πI ≤ H ≤ πI` and
`‖e^{iH} − I‖_f ≤ ε`. Then `|‖H‖_f − ‖e^{iH} − I‖_f| ≤ (π²/16)√d ε²` (normalized Frobenius
norm; `e^{iH}` the matrix exponential). Hermiticity of `H` is part of `H + πI ⪰ 0`. -/
theorem solution (d : ℕ) (hd : 1 ≤ d) (H : Matrix (Fin d) (Fin d) ℂ)
    (hlow : (H + (Real.pi : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef)
    (hup : ((Real.pi : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H).PosSemidef) (ε : ℝ)
    (hε : frobN (NormedSpace.exp (Complex.I • H) - 1) ≤ ε) :
    |frobN H - frobN (NormedSpace.exp (Complex.I • H) - 1)| ≤
      Real.pi ^ 2 / 16 * Real.sqrt d * ε ^ 2  := by
  have hπH : ((Real.pi : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hH : H.IsHermitian := by
    have := hlow.1.sub hπH
    simpa using this
  set Um : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hUm
  set θ := hH.eigenvalues with hθ
  have hU1 : star Um * Um = 1 := Matrix.mem_unitaryGroup_iff'.1 hH.eigenvectorUnitary.2
  have hU2 : Um * star Um = 1 := Matrix.mem_unitaryGroup_iff.1 hH.eigenvectorUnitary.2
  have hspec : H = Um * diagonal (fun j => ((θ j : ℝ) : ℂ)) * star Um := by
    have := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at this
    exact this
  -- the eigenvalues lie in `[-π, π]`
  have hdiagH : star Um * H * Um = diagonal (fun j => ((θ j : ℝ) : ℂ)) := by
    conv_lhs => rw [hspec]
    calc star Um * (Um * diagonal (fun j => ((θ j : ℝ) : ℂ)) * star Um) * Um
        = (star Um * Um) * diagonal (fun j => ((θ j : ℝ) : ℂ)) * (star Um * Um) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (fun j => ((θ j : ℝ) : ℂ)) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hθlow : ∀ j, -Real.pi ≤ θ j := by
    intro j
    have h := (hlow.conjTranspose_mul_mul_same Um).diag_nonneg (i := j)
    rw [← Matrix.star_eq_conjTranspose, Matrix.mul_add, Matrix.add_mul, hdiagH,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1] at h
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h
    have := Complex.nonneg_iff.1 h
    simp at this
    linarith
  have hθup : ∀ j, θ j ≤ Real.pi := by
    intro j
    have h := (hup.conjTranspose_mul_mul_same Um).diag_nonneg (i := j)
    rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, hdiagH,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU1] at h
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h
    have := Complex.nonneg_iff.1 h
    simp at this
    linarith
  -- the exponential
  have hinv : Um⁻¹ = star Um := Matrix.inv_eq_left_inv hU1
  have hUunit : IsUnit Um := (Matrix.isUnit_iff_isUnit_det Um).2
    (Matrix.isUnit_det_of_left_inverse hU1)
  have hexp : NormedSpace.exp (Complex.I • H) - 1 =
      Um * diagonal (fun j => Complex.exp (Complex.I * θ j) - 1) * star Um := by
    have e1 : Complex.I • H = Um * diagonal (fun j => Complex.I * ((θ j : ℝ) : ℂ)) * Um⁻¹ := by
      rw [hinv, hspec]
      have : diagonal (fun j => Complex.I * ((θ j : ℝ) : ℂ)) =
          Complex.I • diagonal (fun j => ((θ j : ℝ) : ℂ)) := by
        rw [← Matrix.diagonal_smul]
        rfl
      rw [this, Matrix.mul_smul, Matrix.smul_mul]
    rw [e1, Matrix.exp_conj _ _ hUunit, Matrix.exp_diagonal, hinv]
    have e2 : (1 : Matrix (Fin d) (Fin d) ℂ) = Um * 1 * star Um := by
      rw [Matrix.mul_one, hU2]
    conv_lhs => rw [e2]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 3
    funext j
    simp only [Pi.sub_apply, Pi.coe_exp]
    rw [← Complex.exp_eq_exp_ℂ]
  -- the two normalized Frobenius norms
  have hfH : frobN H = Real.sqrt ((∑ j, |θ j| ^ 2) / d) := by
    conv_lhs => rw [hspec]
    rw [frobN_conj' _ _ hU1, frobN_diag']
    congr 3
    funext j
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hfE : frobN (NormedSpace.exp (Complex.I • H) - 1) =
      Real.sqrt ((∑ j, ‖Complex.exp (Complex.I * θ j) - 1‖ ^ 2) / d) := by
    rw [hexp, frobN_conj' _ _ hU1, frobN_diag']
  rw [hfE] at hε
  rw [hfH, hfE]
  -- the scalar estimates
  set t : Fin d → ℝ := fun j => |θ j| with ht
  set sv : Fin d → ℝ := fun j => ‖Complex.exp (Complex.I * θ j) - 1‖ with hsv
  have hsc := fun j => scalar9' (θ j) (hθlow j) (hθup j)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  set c := Real.pi ^ 2 / 16 with hc
  have hc0 : 0 ≤ c := by positivity
  -- ℓ² estimate
  have hdiff : |Real.sqrt (∑ j, t j ^ 2) - Real.sqrt (∑ j, sv j ^ 2)| ≤ c * ∑ j, sv j ^ 2 := by
    have hn1 : Real.sqrt (∑ j, t j ^ 2) = ‖(WithLp.toLp 2 t : EuclideanSpace ℝ (Fin d))‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp [Real.norm_eq_abs, sq_abs]
    have hn2 : Real.sqrt (∑ j, sv j ^ 2) = ‖(WithLp.toLp 2 sv : EuclideanSpace ℝ (Fin d))‖ := by
      rw [EuclideanSpace.norm_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp [Real.norm_eq_abs, sq_abs]
    rw [hn1, hn2]
    refine le_trans (abs_norm_sub_norm_le _ _) ?_
    rw [EuclideanSpace.norm_eq]
    have hle : ∑ j, ‖((WithLp.toLp 2 t : EuclideanSpace ℝ (Fin d)) -
        (WithLp.toLp 2 sv : EuclideanSpace ℝ (Fin d))) j‖ ^ 2 ≤ (c * ∑ j, sv j ^ 2) ^ 2 := by
      calc ∑ j, ‖((WithLp.toLp 2 t : EuclideanSpace ℝ (Fin d)) -
            (WithLp.toLp 2 sv : EuclideanSpace ℝ (Fin d))) j‖ ^ 2
          = ∑ j, (t j - sv j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j _
            simp [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ j, (c * sv j ^ 2) ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            obtain ⟨h0, h1⟩ := hsc j
            exact pow_le_pow_left₀ h0 h1 2
        _ = c ^ 2 * ∑ j, (sv j ^ 2) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ ≤ c ^ 2 * (∑ j, sv j ^ 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_sq_le_sq_sum' (fun j => sv j ^ 2) (fun j => by positivity)
        _ = (c * ∑ j, sv j ^ 2) ^ 2 := by ring
    calc Real.sqrt (∑ j, ‖((WithLp.toLp 2 t : EuclideanSpace ℝ (Fin d)) -
          (WithLp.toLp 2 sv : EuclideanSpace ℝ (Fin d))) j‖ ^ 2)
        ≤ Real.sqrt ((c * ∑ j, sv j ^ 2) ^ 2) := Real.sqrt_le_sqrt hle
      _ = c * ∑ j, sv j ^ 2 := Real.sqrt_sq (by positivity)
  -- conclusion
  have hB0 : 0 ≤ ∑ j, sv j ^ 2 := by positivity
  have hbε : Real.sqrt ((∑ j, sv j ^ 2) / d) ≤ ε := hε
  have hb0 : 0 ≤ Real.sqrt ((∑ j, sv j ^ 2) / d) := Real.sqrt_nonneg _
  have hb2 : (∑ j, sv j ^ 2) / d ≤ ε ^ 2 := by
    have := pow_le_pow_left₀ hb0 hbε 2
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ d), Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ d),
    ← sub_div, abs_div, abs_of_pos hsd, div_le_iff₀ hsd]
  have hdd : (d : ℝ) = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt (by linarith)).symm
  calc |Real.sqrt (∑ j, t j ^ 2) - Real.sqrt (∑ j, sv j ^ 2)| ≤ c * ∑ j, sv j ^ 2 := hdiff
    _ = c * Real.sqrt d * ((∑ j, sv j ^ 2) / d) * Real.sqrt d := by
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        field_simp
        rw [Real.sq_sqrt (by positivity)]
    _ ≤ c * Real.sqrt d * ε ^ 2 * Real.sqrt d := by gcongr
