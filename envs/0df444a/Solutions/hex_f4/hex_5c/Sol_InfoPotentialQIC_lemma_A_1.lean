-- Prove2me | solution 1 for InfoPotentialQIC.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:46:44.660486+00:00
-- url     : https://prove2.me/submissions/3cd50898-841a-4382-9b19-d19e04d8fab5

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential
import Theorems.hex_c4.hex_44.Thm_InfoPotentialQIC_lemma_3_2

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator MatrixOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace InfoPotentialQIC

noncomputable section

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma psd_quad_zero (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (v : ι → ℂ)
    (h : star v ⬝ᵥ (ρ *ᵥ v) = 0) : ρ *ᵥ v = 0 := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  have e : star v ⬝ᵥ (ρ *ᵥ v) = star (S *ᵥ v) ⬝ᵥ (S *ᵥ v) := by
    rw [hS, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_eq_conjTranspose]
  rw [e] at h
  have hSv : S *ᵥ v = 0 := dotProduct_star_self_eq_zero.mp h
  rw [hS, ← mulVec_mulVec, hSv, mulVec_zero]

private lemma loewner_quad (ρ σ : Matrix ι ι ℂ) (c : ℝ) (h : LoewnerLE ρ ((c : ℂ) • σ)) (v : ι → ℂ) :
    (star v ⬝ᵥ (ρ *ᵥ v)).re ≤ c * (star v ⬝ᵥ (σ *ᵥ v)).re := by
  have := h.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul] at this
  have h2 := (Complex.nonneg_iff.mp this).1
  simp only [Complex.sub_re, Complex.zero_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at h2
  linarith

private lemma quad_re_nonneg (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ (ρ *ᵥ v)).re := (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).1

private lemma quad_im_zero (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (v : ι → ℂ) :
    (star v ⬝ᵥ (ρ *ᵥ v)).im = 0 := ((Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg v)).2).symm

private lemma ker_of_loewner (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : LoewnerLE ρ ((6 : ℂ) • σ)) (v : ι → ℂ) (hv : σ *ᵥ v = 0) : ρ *ᵥ v = 0 := by
  apply psd_quad_zero ρ hρ v
  have h1 := loewner_quad ρ σ 6 (by exact_mod_cast h) v
  rw [hv, dotProduct_zero, Complex.zero_re, mul_zero] at h1
  have h2 := quad_re_nonneg ρ hρ v
  have h3 := quad_im_zero ρ hρ v
  apply Complex.ext
  · simp only [Complex.zero_re]; linarith
  · simpa using h3

private lemma spec_mul (σ : Matrix ι ι ℂ) (hσ : σ.IsHermitian) :
    star (hσ.eigenvectorUnitary : Matrix ι ι ℂ) * σ =
      diagonal (fun i => ((hσ.eigenvalues i : ℝ) : ℂ)) * star (hσ.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set U : Matrix ι ι ℂ := (hσ.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hst := hσ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hst
  conv_lhs => rw [hst]
  rw [← hUdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  rfl

private lemma supp_le (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : LoewnerLE ρ ((6 : ℂ) • σ)) : SuppLE ρ σ := by
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  set U : Matrix ι ι ℂ := (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hσ.1.eigenvalues with hlam
  set y := ρ *ᵥ x with hy
  have hcol : ∀ i, σ *ᵥ (fun j => U j i) = (lam i : ℂ) • (fun j => U j i) := by
    intro i
    have := hσ.1.mulVec_eigenvectorBasis i
    have e : (⇑(hσ.1.eigenvectorBasis i) : ι → ℂ) = fun j => U j i := by
      ext j
      rw [hUdef, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [e] at this
    rw [this]
    ext j
    rw [Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  have key : ∀ i, lam i = 0 → (star U *ᵥ y) i = 0 := by
    intro i hi
    have hk : σ *ᵥ (fun j => U j i) = 0 := by rw [hcol i, hi]; simp
    have hρk := ker_of_loewner ρ σ hρ hσ h _ hk
    -- (star U *ᵥ y) i = Σ_j conj(U j i) * y j = star(col) ⬝ᵥ (ρ x) = star(ρ col) ⬝ᵥ x = 0
    have e1 : (star U *ᵥ y) i = star (fun j => U j i) ⬝ᵥ (ρ *ᵥ x) := by
      simp only [mulVec, dotProduct, star_apply, Pi.star_apply, hy]
    rw [e1, dotProduct_mulVec]
    have e2 : star (fun j => U j i) ᵥ* ρ = star (ρ *ᵥ (fun j => U j i)) := by
      rw [star_mulVec, hρ.1.eq]
    rw [e2, hρk, star_zero, zero_dotProduct]
  refine ⟨U *ᵥ (diagonal (fun i => ((lam i : ℂ))⁻¹) *ᵥ (star U *ᵥ y)), ?_⟩
  show σ *ᵥ _ = y
  have hst := hσ.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hst
  set D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hσ.1.eigenvalues) with hD
  set w := diagonal (fun i => ((lam i : ℂ))⁻¹) *ᵥ (star U *ᵥ y) with hw
  have step1 : σ *ᵥ (U *ᵥ w) = U *ᵥ (D *ᵥ w) := by
    rw [hst, ← hUdef, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec w (star U) U, hU1, one_mulVec]
  rw [step1, hw, mulVec_mulVec _ D _, hD, diagonal_mul_diagonal]
  have e3 : diagonal (fun i => (RCLike.ofReal ∘ hσ.1.eigenvalues) i * ((lam i : ℂ))⁻¹) *ᵥ (star U *ᵥ y) =
      star U *ᵥ y := by
    ext i
    rw [mulVec_diagonal]
    simp only [Function.comp]
    by_cases hi : lam i = 0
    · rw [key i hi, mul_zero]
    · have : ((lam i : ℂ)) ≠ 0 := by exact_mod_cast hi
      rw [show (RCLike.ofReal (hσ.1.eigenvalues i) : ℂ) = (lam i : ℂ) from rfl, mul_inv_cancel₀ this, one_mul]
  rw [e3, mulVec_mulVec, hU2, one_mulVec]

private lemma suppProj_ker (σ : Matrix ι ι ℂ) (hσ : σ.IsHermitian) (v : ι → ℂ) (hv : σ *ᵥ v = 0) :
    suppProj σ *ᵥ v = 0 := by
  set U : Matrix ι ι ℂ := (hσ.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have h1 : diagonal (fun i => ((hσ.eigenvalues i : ℝ) : ℂ)) *ᵥ (star U *ᵥ v) = 0 := by
    rw [mulVec_mulVec, ← spec_mul σ hσ, ← mulVec_mulVec, hv, mulVec_zero]
  unfold suppProj
  rw [hσ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← hUdef]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have h2 : diagonal (RCLike.ofReal ∘ (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) ∘ hσ.eigenvalues) *ᵥ
      (star U *ᵥ v) = 0 := by
    ext i
    have := congrFun h1 i
    rw [mulVec_diagonal] at this ⊢
    simp only [Function.comp, Pi.zero_apply] at this ⊢
    by_cases hi : hσ.eigenvalues i = 0
    · rw [if_pos hi]; simp
    · rw [if_neg hi]
      have : ((hσ.eigenvalues i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
      have h3 := mul_eq_zero.mp (by assumption : ((hσ.eigenvalues i : ℝ) : ℂ) * (star U *ᵥ v) i = 0)
      rcases h3 with h3 | h3
      · exact absurd h3 this
      · rw [h3]; simp
  rw [h2, mulVec_zero]

private lemma re_trace_star (A : Matrix ι ι ℂ) : (trace Aᴴ).re = (trace A).re := by
  rw [trace_conjTranspose]; simp

private lemma lvar_shift (u : ℝ) (ρ σ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (M D : Matrix ι ι ℂ) :
    Lvar u ρ σ (M + D) = Lvar u ρ σ M +
      2 * (trace (Dᴴ * (ρ - σ - ρ * M - (u : ℂ) • (M * σ)))).re -
      (trace (ρ * D * Dᴴ)).re - u * (trace (σ * Dᴴ * D)).re := by
  have c1 : (trace (ρ * M * Dᴴ)).re = (trace (Dᴴ * ρ * M)).re := by
    rw [Matrix.trace_mul_cycle]
  have c2 : (trace (ρ * D * Mᴴ)).re = (trace (Dᴴ * ρ * M)).re := by
    rw [Matrix.trace_mul_cycle]
    have e : (Dᴴ * ρ * M)ᴴ = Mᴴ * ρ * D := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]
    rw [← e, re_trace_star]
  have c3 : (trace (σ * Dᴴ * M)).re = (trace (Dᴴ * M * σ)).re := by
    conv_lhs => rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  have c4 : (trace (σ * Mᴴ * D)).re = (trace (Dᴴ * M * σ)).re := by
    have e : (Dᴴ * M * σ)ᴴ = σ * Mᴴ * D := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hσ.eq, Matrix.mul_assoc]
    rw [← e, re_trace_star]
  unfold Lvar
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re,
    Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [show (trace (Dᴴ * (ρ * M))).re = (trace (Dᴴ * ρ * M)).re by rw [Matrix.mul_assoc],
    show (trace (Dᴴ * (M * σ))).re = (trace (Dᴴ * M * σ)).re by rw [Matrix.mul_assoc]]
  simp only [Matrix.mul_assoc] at c1 c2 c3 c4 ⊢
  rw [c1, c2, c3, c4]
  ring

private lemma trace_psd_re_nonneg (P : Matrix ι ι ℂ) (hP : P.PosSemidef) : 0 ≤ (trace P).re :=
  (Complex.nonneg_iff.mp hP.trace_nonneg).1

private lemma lvar_le (u : ℝ) (hu : 0 ≤ u) (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (M : Matrix ι ι ℂ) (hM : ρ * M + (u : ℂ) • (M * σ) = ρ - σ) (Z : Matrix ι ι ℂ) :
    Lvar u ρ σ Z ≤ Lvar u ρ σ M := by
  have h := lvar_shift u ρ σ hρ.1 hσ.1 M (Z - M)
  rw [add_sub_cancel] at h
  have hE : ρ - σ - ρ * M - (u : ℂ) • (M * σ) = 0 := by rw [← hM]; abel
  rw [hE, Matrix.mul_zero, trace_zero, Complex.zero_re, mul_zero, add_zero] at h
  have h1 : 0 ≤ (trace (ρ * (Z - M) * (Z - M)ᴴ)).re := by
    rw [Matrix.trace_mul_cycle]
    exact trace_psd_re_nonneg _ (hρ.conjTranspose_mul_mul_same (Z - M))
  have h2 : 0 ≤ (trace (σ * (Z - M)ᴴ * (Z - M))).re := by
    rw [Matrix.trace_mul_cycle]
    have := hσ.conjTranspose_mul_mul_same (Z - M)ᴴ
    rw [conjTranspose_conjTranspose] at this
    exact trace_psd_re_nonneg _ this
  have h3 : 0 ≤ u * (trace (σ * (Z - M)ᴴ * (Z - M))).re := mul_nonneg hu h2
  linarith

private lemma dot_cs (x y : ι → ℂ) :
    ‖star x ⬝ᵥ y‖ ^ 2 ≤ (star x ⬝ᵥ x).re * (star y ⬝ᵥ y).re := by
  have hx : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hy : (star y ⬝ᵥ y).re = ∑ i, ‖y i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hx, hy]
  have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Pi.star_apply, norm_mul, norm_star]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x i‖) (fun i => ‖y i‖)
  have h3 : ‖star x ⬝ᵥ y‖ ≤ Real.sqrt (∑ i, ‖x i‖ ^ 2) * Real.sqrt (∑ i, ‖y i‖ ^ 2) := h1.trans h2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h4
  exact h4

private lemma psd_cs (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (w v : ι → ℂ) :
    ‖star w ⬝ᵥ (ρ *ᵥ v)‖ ^ 2 ≤ (star w ⬝ᵥ (ρ *ᵥ w)).re * (star v ⬝ᵥ (ρ *ᵥ v)).re := by
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h0
  have e : ∀ x y : ι → ℂ, star x ⬝ᵥ (ρ *ᵥ y) = star (S *ᵥ x) ⬝ᵥ (S *ᵥ y) := by
    intro x y
    rw [hS, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, star_eq_conjTranspose]
  rw [e, e, e]
  exact dot_cs _ _

private lemma top_eigvec [Nonempty ι] (B : Matrix ι ι ℂ) :
    ∃ v : ι → ℂ, star v ⬝ᵥ v = 1 ∧ (Bᴴ * B) *ᵥ v = (((‖B‖ ^ 2 : ℝ)) : ℂ) • v := by
  set X := Bᴴ * B with hX
  have hXpsd : X.PosSemidef := posSemidef_conjTranspose_mul_self B
  have hXH := hXpsd.1
  obtain ⟨i, hi⟩ := Finite.exists_max hXH.eigenvalues
  have hnormX : ‖X‖ = ‖B‖ ^ 2 := by
    rw [hX, ← star_eq_conjTranspose, CStarRing.norm_star_mul_self, sq]
  have hle1 : ‖X‖ ≤ hXH.eigenvalues i := by
    have h0 : 0 ≤ X := Matrix.nonneg_iff_posSemidef.mpr hXpsd
    rw [CStarAlgebra.norm_le_iff_le_algebraMap X (hXpsd.eigenvalues_nonneg i) h0,
      le_algebraMap_iff_spectrum_le (ha := hXH), hXH.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨j, rfl⟩
    exact hi j
  have hle2 : hXH.eigenvalues i ≤ ‖X‖ := by
    have hmem := hXH.eigenvalues_mem_spectrum_real i
    have h1 := spectrum.norm_le_norm_of_mem (𝕜 := ℝ) hmem
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  have heig : hXH.eigenvalues i = ‖B‖ ^ 2 := by rw [← hnormX]; linarith
  refine ⟨⇑(hXH.eigenvectorBasis i), ?_, ?_⟩
  · have h1 := (hXH.eigenvectorBasis.orthonormal).1 i
    rw [EuclideanSpace.norm_eq] at h1
    have h2 := Real.sq_sqrt (show 0 ≤ ∑ s, ‖(hXH.eigenvectorBasis i) s‖ ^ 2 by positivity)
    rw [h1] at h2
    have h3 : ∑ s, ‖(hXH.eigenvectorBasis i) s‖ ^ 2 = 1 := by rw [one_pow] at h2; linarith
    apply Complex.ext
    · simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re]
      refine Eq.trans ?_ h3
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.one_im]
      refine Finset.sum_eq_zero (fun s _ => ?_)
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
  · rw [hXH.mulVec_eigenvectorBasis i, heig]
    ext s
    rw [Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]

private lemma norm_B_le [Nonempty ι] (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) (ρ σ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : LoewnerLE ρ ((6 : ℂ) • σ))
    (M : Matrix ι ι ℂ) (hPMP : M = suppProj σ * M * suppProj σ)
    (heq : ρ * M + (u : ℂ) • (M * σ) = ρ - σ) :
    ‖(1 : Matrix ι ι ℂ) + (u : ℂ) • M‖ ≤ 3 := by
  obtain ⟨hu1, hu2⟩ := hu
  set B : Matrix ι ι ℂ := 1 + (u : ℂ) • M with hBdef
  have hBeq : ρ * B + (u : ℂ) • (B * σ) = (((u + 1 : ℝ)) : ℂ) • ρ := by
    have e1 : ρ * B + (u : ℂ) • (B * σ) = ρ + (u : ℂ) • (ρ * M + (u : ℂ) • (M * σ)) + (u : ℂ) • σ := by
      rw [hBdef, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.smul_mul]
      simp only [smul_add]
      abel
    rw [e1, heq, smul_sub]
    push_cast
    rw [add_smul, one_smul]
    abel
  by_contra hcon
  push Not at hcon
  set sB := ‖B‖ with hsB
  have hs0 : 0 < sB := by linarith
  obtain ⟨v, hv1, hv2⟩ := top_eigvec B
  set w : ι → ℂ := ((sB : ℂ))⁻¹ • (B *ᵥ v) with hw
  have hsC : (sB : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hBv : B *ᵥ v = (sB : ℂ) • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ hsC, one_smul]
  have hBw : Bᴴ *ᵥ w = (sB : ℂ) • v := by
    rw [hw, mulVec_smul, mulVec_mulVec, hv2, smul_smul]
    rw [show ((sB ^ 2 : ℝ) : ℂ) = (sB : ℂ) * (sB : ℂ) by push_cast; ring, ← mul_assoc,
      inv_mul_cancel₀ hsC, one_mul]
  -- quadratic forms
  set a := (star w ⬝ᵥ (ρ *ᵥ w)).re with ha
  set b := (star v ⬝ᵥ (σ *ᵥ v)).re with hb
  have ha0 : 0 ≤ a := quad_re_nonneg ρ hρ w
  have hb0 : 0 ≤ b := quad_re_nonneg σ hσ v
  have e : star w ᵥ* B = star ((sB : ℂ) • v) := by
    rw [← hBw, star_mulVec, conjTranspose_conjTranspose]
  have t1 : star w ⬝ᵥ ((ρ * B) *ᵥ v) = (sB : ℂ) * (star w ⬝ᵥ (ρ *ᵥ w)) := by
    rw [← mulVec_mulVec, hBv, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have t2 : star w ⬝ᵥ (B *ᵥ (σ *ᵥ v)) = (sB : ℂ) * (star v ⬝ᵥ (σ *ᵥ v)) := by
    rw [dotProduct_mulVec, e, star_smul, smul_dotProduct, smul_eq_mul]
    simp [Complex.conj_ofReal]
  have hkey : star w ⬝ᵥ ((ρ * B + (u : ℂ) • (B * σ)) *ᵥ v) =
      (sB : ℂ) * (star w ⬝ᵥ (ρ *ᵥ w)) + (u : ℂ) * (sB : ℂ) * (star v ⬝ᵥ (σ *ᵥ v)) := by
    rw [add_mulVec, dotProduct_add, t1, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, t2]
    ring
  rw [hBeq, smul_mulVec, dotProduct_smul, smul_eq_mul] at hkey
  have him_w : (star w ⬝ᵥ (ρ *ᵥ w)).im = 0 := quad_im_zero ρ hρ w
  have him_v : (star v ⬝ᵥ (σ *ᵥ v)).im = 0 := quad_im_zero σ hσ v
  have hre : (u + 1) * (star w ⬝ᵥ (ρ *ᵥ v)).re = sB * a + u * sB * b := by
    have := congrArg Complex.re hkey
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul,
      show (u : ℂ) * (sB : ℂ) = ((u * sB : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul] at this
    rw [this, ha, hb]
  -- hre : (u+1) * Re⟨w,ρv⟩ = sB * a + u * sB * b
  set z := star w ⬝ᵥ (ρ *ᵥ v) with hz
  have hcs : ‖z‖ ^ 2 ≤ a * (star v ⬝ᵥ (ρ *ᵥ v)).re := psd_cs ρ hρ w v
  have h6 : (star v ⬝ᵥ (ρ *ᵥ v)).re ≤ 6 * b := loewner_quad ρ σ 6 (by exact_mod_cast h) v
  have hzre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  by_cases hab : a + u * b = 0
  · -- degenerate case
    have hb' : b = 0 := by nlinarith
    have hσv : σ *ᵥ v = 0 := by
      apply psd_quad_zero σ hσ v
      apply Complex.ext
      · simpa [hb] using hb'
      · simpa using him_v
    have hPv : suppProj σ *ᵥ v = 0 := suppProj_ker σ hσ.1 v hσv
    have hMv : M *ᵥ v = 0 := by
      rw [hPMP, ← mulVec_mulVec, hPv, mulVec_zero]
    have hBv' : B *ᵥ v = v := by rw [hBdef, add_mulVec, one_mulVec, smul_mulVec, hMv, smul_zero, add_zero]
    have e1 : star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = (((sB ^ 2 : ℝ)) : ℂ) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hv2, dotProduct_smul, hv1, smul_eq_mul, mul_one]
    rw [hBv', hv1] at e1
    have : sB ^ 2 = 1 := by exact_mod_cast e1.symm
    nlinarith
  · have hpos : 0 < a + u * b := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    have h1 : sB * (a + u * b) ≤ (u + 1) * ‖z‖ := by nlinarith
    have h2 : (sB * (a + u * b)) ^ 2 ≤ (u + 1) ^ 2 * (6 * a * b) := by
      have h0 : 0 ≤ sB * (a + u * b) := by positivity
      calc (sB * (a + u * b)) ^ 2 ≤ ((u + 1) * ‖z‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = (u + 1) ^ 2 * ‖z‖ ^ 2 := by ring
        _ ≤ (u + 1) ^ 2 * (a * (6 * b)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact hcs.trans (mul_le_mul_of_nonneg_left h6 ha0)
        _ = (u + 1) ^ 2 * (6 * a * b) := by ring
    have h3 : 4 * u * (a * b) ≤ (a + u * b) ^ 2 := by nlinarith [sq_nonneg (a - u * b)]
    have h4 : sB ^ 2 * (4 * u) ≤ 6 * (u + 1) ^ 2 := by
      have : sB ^ 2 * (a + u * b) ^ 2 * (4 * u) ≤ 6 * (u + 1) ^ 2 * (a + u * b) ^ 2 := by
        have e : (sB * (a + u * b)) ^ 2 = sB ^ 2 * (a + u * b) ^ 2 := by ring
        rw [e] at h2
        nlinarith
      have hp2 : 0 < (a + u * b) ^ 2 := by positivity
      nlinarith
    have h5 : 6 * (u + 1) ^ 2 ≤ 36 * u := by nlinarith
    have h6 : sB ^ 2 * (4 * u) ≤ 36 * u := le_trans h4 h5
    have h7 : sB ^ 2 ≤ 9 := by
      by_contra hc
      push Not at hc
      have : 9 * (4 * u) < sB ^ 2 * (4 * u) := mul_lt_mul_of_pos_right hc (by linarith)
      linarith
    have h8 : 9 < sB ^ 2 := by nlinarith
    linarith

private lemma entry_le_norm (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  have h := l2_opNorm_mulVec A (EuclideanSpace.single j (1 : ℂ))
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have e : A i j = ((EuclideanSpace.equiv ι ℂ).symm (A *ᵥ (EuclideanSpace.single j (1 : ℂ)))) i := by
    simp [EuclideanSpace.single, mulVec, dotProduct, Pi.single_apply]
  rw [e]
  exact PiLp.norm_apply_le _ i

private lemma norm_conj_unitary (X U : Matrix ι ι ℂ) (hU : U ∈ unitary (Matrix ι ι ℂ)) :
    ‖star U * X * U‖ ≤ ‖X‖ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : star U * X * U = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; exact norm_nonneg _
  have h1 : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary hU
  have h2 : ‖star U‖ = 1 := by rw [norm_star, h1]
  calc ‖star U * X * U‖ ≤ ‖star U * X‖ * ‖U‖ := norm_mul_le _ _
    _ ≤ ‖star U‖ * ‖X‖ * ‖U‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖X‖ := by rw [h1, h2]; ring

private lemma trace_cfc (Δ : Matrix ι ι ℂ) (hΔ : Δ.IsHermitian) (f : ℝ → ℝ) :
    trace (cfc f Δ) = ∑ i, ((f (hΔ.eigenvalues i) : ℝ) : ℂ) := by
  rw [hΔ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, trace_diagonal]
  rfl

private lemma traceNorm_herm (Δ : Matrix ι ι ℂ) (hΔ : Δ.IsHermitian) :
    traceNorm Δ = ∑ i, |hΔ.eigenvalues i| := by
  unfold traceNorm
  have e1 : Δᴴ * Δ = cfc (fun x : ℝ => x * x) Δ := by
    rw [cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) Δ, cfc_id' ℝ Δ, hΔ.eq]
  have e2 : cfc Real.sqrt (cfc (fun x : ℝ => x * x) Δ) = cfc (fun x : ℝ => |x|) Δ := by
    rw [← cfc_comp Real.sqrt (fun x : ℝ => x * x) Δ]
    congr 1
    ext x
    simp [Function.comp, Real.sqrt_mul_self_eq_abs]
  rw [e1, e2, trace_cfc Δ hΔ, Complex.re_sum]
  simp

private lemma trace_dual (Δ X : Matrix ι ι ℂ) (hΔ : Δ.IsHermitian) :
    |(trace (Δ * X)).re| ≤ traceNorm Δ * ‖X‖ := by
  set U : Matrix ι ι ℂ := (hΔ.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hU : U ∈ unitary (Matrix ι ι ℂ) := (hΔ.eigenvectorUnitary).2
  have hst := hΔ.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hst
  have e : trace (Δ * X) = ∑ i, ((hΔ.eigenvalues i : ℝ) : ℂ) * (star U * X * U) i i := by
    conv_lhs => rw [hst]
    rw [← hUdef, show U * diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) * star U * X =
      U * (diagonal (RCLike.ofReal ∘ hΔ.eigenvalues) * (star U * X)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.trace, diag_apply, diagonal_mul, Function.comp]
    rfl
  rw [e, Complex.re_sum]
  have hnorm := norm_conj_unitary X U hU
  calc |∑ i, (((hΔ.eigenvalues i : ℝ) : ℂ) * (star U * X * U) i i).re|
      ≤ ∑ i, |(((hΔ.eigenvalues i : ℝ) : ℂ) * (star U * X * U) i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |hΔ.eigenvalues i| * ‖X‖ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [Complex.re_ofReal_mul, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (Complex.abs_re_le_norm _).trans ((entry_le_norm _ i i).trans hnorm)
    _ = traceNorm Δ * ‖X‖ := by rw [traceNorm_herm Δ hΔ, Finset.sum_mul]

private lemma norm_M_le [Nonempty ι] (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) (ρ σ : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : LoewnerLE ρ ((6 : ℂ) • σ))
    (M : Matrix ι ι ℂ) (hPMP : M = suppProj σ * M * suppProj σ)
    (heq : ρ * M + (u : ℂ) • (M * σ) = ρ - σ) : ‖M‖ ≤ 4 := by
  have hB := norm_B_le u hu ρ σ hρ hσ h M hPMP heq
  obtain ⟨hu1, hu2⟩ := hu
  have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by linarith)
  have hM : M = (u : ℂ)⁻¹ • ((1 + (u : ℂ) • M) - 1) := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hu0, one_smul]
  rw [hM, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : ‖(1 + (u : ℂ) • M) - 1‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith
  have h2 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
  calc u⁻¹ * ‖(1 + (u : ℂ) • M) - 1‖ ≤ 1 * 4 :=
        mul_le_mul h2 h1 (norm_nonneg _) (by norm_num)
    _ = 4 := by ring

private lemma lvar_form (u : ℝ) (ρ σ : Matrix ι ι ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (M : Matrix ι ι ℂ) :
    Lvar u ρ σ M = (trace (ρ * (M + Mᴴ - M * Mᴴ))).re +
      (trace (σ * (-M - Mᴴ - (u : ℂ) • (Mᴴ * M)))).re := by
  have f1 : (trace (ρ * M)).re = (trace (Mᴴ * ρ)).re := by
    rw [← re_trace_star (ρ * M), conjTranspose_mul, hρ.eq]
  have f2 : (trace (ρ * Mᴴ)).re = (trace (Mᴴ * ρ)).re := by rw [Matrix.trace_mul_comm]
  have f3 : (trace (σ * M)).re = (trace (Mᴴ * σ)).re := by
    rw [← re_trace_star (σ * M), conjTranspose_mul, hσ.eq]
  have f4 : (trace (σ * Mᴴ)).re = (trace (Mᴴ * σ)).re := by rw [Matrix.trace_mul_comm]
  unfold Lvar
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, trace_add, trace_sub,
    trace_neg, trace_smul, Complex.add_re, Complex.sub_re, Complex.neg_re, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc]
  rw [f1, f2, f3, f4]
  ring

private lemma core [Nonempty ι] (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) (ρ σ ρ' σ' : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ' : ρ'.PosSemidef) (hσ' : σ'.PosSemidef)
    (h₁ : LoewnerLE ρ ((6 : ℂ) • σ)) (h₂ : LoewnerLE ρ' ((6 : ℂ) • σ')) :
    ∃ X Y : Matrix ι ι ℂ, ‖X‖ ≤ 24 ∧ ‖Y‖ ≤ 40 ∧
      Fu u ρ σ - Fu u ρ' σ' ≤ (trace ((ρ - ρ') * X)).re + (trace ((σ - σ') * Y)).re := by
  have hu0 : 0 < u := by linarith [hu.1]
  obtain ⟨_, hPMP, heq, hL, _⟩ := (lemma_3_2 u hu0 ρ σ hρ hσ (supp_le ρ σ hρ hσ h₁)).1
  obtain ⟨_, _, heq', hL', _⟩ := (lemma_3_2 u hu0 ρ' σ' hρ' hσ' (supp_le ρ' σ' hρ' hσ' h₂)).1
  set M := fuSolution u ρ σ with hMdef
  have hle := lvar_le u hu0.le ρ' σ' hρ' hσ' (fuSolution u ρ' σ') heq' M
  have hMn : ‖M‖ ≤ 4 := norm_M_le u hu ρ σ hρ hσ h₁ M hPMP heq
  have hMs : ‖Mᴴ‖ = ‖M‖ := by rw [← star_eq_conjTranspose, norm_star]
  refine ⟨M + Mᴴ - M * Mᴴ, -M - Mᴴ - (u : ℂ) • (Mᴴ * M), ?_, ?_, ?_⟩
  · calc ‖M + Mᴴ - M * Mᴴ‖ ≤ ‖M + Mᴴ‖ + ‖M * Mᴴ‖ := norm_sub_le _ _
      _ ≤ (‖M‖ + ‖Mᴴ‖) + ‖M‖ * ‖Mᴴ‖ := add_le_add (norm_add_le _ _) (norm_mul_le _ _)
      _ ≤ 24 := by rw [hMs]; nlinarith [norm_nonneg M]
  · have hu2 : u ≤ 2 := hu.2
    calc ‖-M - Mᴴ - (u : ℂ) • (Mᴴ * M)‖ ≤ ‖-M - Mᴴ‖ + ‖(u : ℂ) • (Mᴴ * M)‖ := norm_sub_le _ _
      _ ≤ (‖M‖ + ‖Mᴴ‖) + u * (‖Mᴴ‖ * ‖M‖) := by
          apply add_le_add
          · refine (norm_sub_le _ _).trans ?_; rw [norm_neg]
          · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hu0.le]
            exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hu0.le
      _ ≤ 40 := by
          rw [hMs]
          have h16 : ‖M‖ * ‖M‖ ≤ 16 := by nlinarith [norm_nonneg M]
          have : u * (‖M‖ * ‖M‖) ≤ 2 * 16 := mul_le_mul hu2 h16 (by positivity) (by norm_num)
          linarith
  · have e1 := lvar_form u ρ σ hρ.1 hσ.1 M
    have e2 := lvar_form u ρ' σ' hρ'.1 hσ'.1 M
    rw [← hL', ← hL]
    simp only [Matrix.sub_mul, trace_sub, Complex.sub_re]
    linarith

private lemma traceNorm_neg (Δ : Matrix ι ι ℂ) : traceNorm (-Δ) = traceNorm Δ := by
  unfold traceNorm
  rw [conjTranspose_neg, neg_mul_neg]

private lemma traceNorm_nonneg_herm (Δ : Matrix ι ι ℂ) (hΔ : Δ.IsHermitian) : 0 ≤ traceNorm Δ := by
  rw [traceNorm_herm Δ hΔ]; positivity

private lemma one_side [Nonempty ι] (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) (ρ σ ρ' σ' : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ' : ρ'.PosSemidef) (hσ' : σ'.PosSemidef)
    (h₁ : LoewnerLE ρ ((6 : ℂ) • σ)) (h₂ : LoewnerLE ρ' ((6 : ℂ) • σ')) :
    Fu u ρ σ - Fu u ρ' σ' ≤ 24 * traceNorm (ρ - ρ') + 40 * traceNorm (σ - σ') := by
  obtain ⟨X, Y, hX, hY, hle⟩ := core u hu ρ σ ρ' σ' hρ hσ hρ' hσ' h₁ h₂
  have hΔρ : (ρ - ρ').IsHermitian := hρ.1.sub hρ'.1
  have hΔσ : (σ - σ').IsHermitian := hσ.1.sub hσ'.1
  have t1 := trace_dual (ρ - ρ') X hΔρ
  have t2 := trace_dual (σ - σ') Y hΔσ
  have n1 := traceNorm_nonneg_herm _ hΔρ
  have n2 := traceNorm_nonneg_herm _ hΔσ
  have b1 : traceNorm (ρ - ρ') * ‖X‖ ≤ traceNorm (ρ - ρ') * 24 := mul_le_mul_of_nonneg_left hX n1
  have b2 : traceNorm (σ - σ') * ‖Y‖ ≤ traceNorm (σ - σ') * 40 := mul_le_mul_of_nonneg_left hY n2
  have a1 := le_abs_self (trace ((ρ - ρ') * X)).re
  have a2 := le_abs_self (trace ((σ - σ') * Y)).re
  linarith

end Core

end

end InfoPotentialQIC

open InfoPotentialQIC in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ ρ' σ' : Matrix ι ι ℂ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (hρ' : IsDensity ρ') (hσ' : IsDensity σ')
    (h₁ : LoewnerLE ρ ((6 : ℂ) • σ)) (h₂ : LoewnerLE ρ' ((6 : ℂ) • σ'))
    (u : ℝ) (hu : u ∈ Set.Icc (1 : ℝ) 2) :
    |Fu u ρ σ - Fu u ρ' σ'| ≤ 24 * traceNorm (ρ - ρ') + 40 * traceNorm (σ - σ') := by
  haveI : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := hρ.2
    rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  have s1 := one_side u hu ρ σ ρ' σ' hρ.1 hσ.1 hρ'.1 hσ'.1 h₁ h₂
  have s2 := one_side u hu ρ' σ' ρ σ hρ'.1 hσ'.1 hρ.1 hσ.1 h₂ h₁
  rw [show ρ' - ρ = -(ρ - ρ') by abel, show σ' - σ = -(σ - σ') by abel, traceNorm_neg,
    traceNorm_neg] at s2
  rw [abs_le]
  constructor <;> linarith
