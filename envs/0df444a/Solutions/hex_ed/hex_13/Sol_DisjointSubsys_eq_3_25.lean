-- Prove2me | solution 1 for DisjointSubsys.eq_3_25
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:19:42.129158+00:00
-- url     : https://prove2.me/submissions/99e932c3-6477-48d2-b2f4-85fda13c9602

import Mathlib
import Definitions.hex_c6.hex_b0.Def_DisjointSubsys_States

noncomputable section

open DisjointSubsys
open Matrix
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

namespace Eq325Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The trace computed in the eigenbasis of a Hermitian matrix. -/
lemma trace_eq_sum_eigenbasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (M : Matrix ι ι ℂ) :
    M.trace = ∑ i, star (⇑(hA.eigenvectorBasis i)) ⬝ᵥ (M *ᵥ ⇑(hA.eigenvectorBasis i)) := by
  set U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h1 : M.trace = (star U * M * U).trace := by
    rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [h1, Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, hU, Matrix.IsHermitian.eigenvectorUnitary_apply]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma star_dot_self_eigenbasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    star (⇑(hA.eigenvectorBasis i)) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
  have h := hA.eigenvectorBasis.orthonormal.1 i
  have h2 : inner ℂ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, h]; norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
  exact h2

end Eq325Aux

open Eq325Aux in
/-- **Eq. (3.25)** (arXiv:2609.00126v1, p. 27; with Eq. (3.24)). For every density matrix `ρ` on a
`D`-dimensional space (`D ≥ 1`), `D(ρ, I/D) = ½‖ρ − I/D‖₁ ≥ 1 − rank(ρ)/D`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    1 - (ρ.rank : ℝ) / (Fintype.card ι : ℝ) ≤ traceDistance ρ (maxMixed ι) := by
  classical
  set D : ℕ := Fintype.card ι with hDdef
  have hD : 0 < D := Fintype.card_pos
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  set X : Matrix ι ι ℂ := ρ - maxMixed ι with hXdef
  have hmm : maxMixed ι = ((D : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := rfl
  have hXsa : IsSelfAdjoint X := by
    have hstar : star ((D : ℂ)⁻¹) = (D : ℂ)⁻¹ := by simp
    show Xᴴ = X
    rw [hXdef, conjTranspose_sub, hρ.1.eq, hmm, conjTranspose_smul, conjTranspose_one, hstar]
  have htrX : X.trace = 0 := by
    rw [hXdef, trace_sub, htr, hmm, trace_smul, trace_one, smul_eq_mul, ← hDdef,
      inv_mul_cancel₀ hDC, sub_self]
  -- `D(ρ, I/D) = tr X⁻`
  have hpm : X⁺ = X + X⁻ := by
    have := CFC.posPart_sub_negPart X hXsa
    exact sub_eq_iff_eq_add.mp this
  have hTD : traceDistance ρ (maxMixed ι) = (X⁻).trace.re := by
    have habs : CFC.abs X = X⁺ + X⁻ := (CFC.posPart_add_negPart X hXsa).symm
    have h1 : traceNorm X = (CFC.abs X).trace.re := rfl
    unfold traceDistance
    rw [← hXdef, h1, habs, hpm, trace_add, trace_add, htrX, zero_add, Complex.add_re]
    ring
  rw [hTD]
  -- work in the eigenbasis of `ρ`
  set b := hρ.1.eigenvectorBasis with hbdef
  set lam := hρ.1.eigenvalues with hlamdef
  have hneg : (X⁻).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg X)
  have hposp : (X⁺).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg X)
  have hterm : ∀ i, (if lam i = 0 then (D : ℝ)⁻¹ else 0) ≤
      (star (⇑(b i)) ⬝ᵥ (X⁻ *ᵥ ⇑(b i))).re := by
    intro i
    have h0 : 0 ≤ (star (⇑(b i)) ⬝ᵥ (X⁻ *ᵥ ⇑(b i))).re :=
      (Complex.le_def.mp (hneg.dotProduct_mulVec_nonneg (⇑(b i)))).1
    have h1 : 0 ≤ (star (⇑(b i)) ⬝ᵥ (X⁺ *ᵥ ⇑(b i))).re :=
      (Complex.le_def.mp (hposp.dotProduct_mulVec_nonneg (⇑(b i)))).1
    have hXb : star (⇑(b i)) ⬝ᵥ (X *ᵥ ⇑(b i)) = (lam i : ℂ) - (D : ℂ)⁻¹ := by
      rw [hXdef, sub_mulVec, dotProduct_sub, hρ.1.mulVec_eigenvectorBasis, hmm, smul_mulVec,
        one_mulVec, dotProduct_smul, dotProduct_smul, star_dot_self_eigenbasis hρ.1 i]
      simp [lam]
    rw [hpm, add_mulVec, dotProduct_add, Complex.add_re, hXb] at h1
    have hre : ((lam i : ℂ) - (D : ℂ)⁻¹).re = lam i - (D : ℝ)⁻¹ := by
      simp
    rw [hre] at h1
    split_ifs with hl
    · rw [hl] at h1; linarith
    · exact h0
  have hsum : (X⁻).trace.re = ∑ i, (star (⇑(b i)) ⬝ᵥ (X⁻ *ᵥ ⇑(b i))).re := by
    rw [trace_eq_sum_eigenbasis hρ.1 (X⁻), Complex.re_sum]
  have hlow : ∑ i, (if lam i = 0 then (D : ℝ)⁻¹ else 0) ≤ (X⁻).trace.re := by
    rw [hsum]; exact Finset.sum_le_sum (fun i _ => hterm i)
  have hcount : ∑ i, (if lam i = 0 then (D : ℝ)⁻¹ else 0) =
      ((D : ℝ) - (ρ.rank : ℝ)) / D := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hrank : ρ.rank = Fintype.card {i // lam i ≠ 0} := hρ.1.rank_eq_card_non_zero_eigs
    have hc : (Finset.univ.filter fun i => lam i = 0).card + Fintype.card {i // lam i ≠ 0} = D := by
      rw [Fintype.card_subtype]
      exact Finset.card_filter_add_card_filter_not _
    have hcR : ((Finset.univ.filter fun i => lam i = 0).card : ℝ) = (D : ℝ) - (ρ.rank : ℝ) := by
      rw [hrank]
      have := congrArg (fun n : ℕ => (n : ℝ)) hc
      push_cast at this
      linarith
    rw [hcR]
    field_simp
  rw [hcount] at hlow
  have : 1 - (ρ.rank : ℝ) / D = ((D : ℝ) - ρ.rank) / D := by field_simp
  rw [this]
  exact hlow
