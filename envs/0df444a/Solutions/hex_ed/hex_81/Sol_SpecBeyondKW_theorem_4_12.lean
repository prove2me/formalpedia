-- Prove2me | solution 1 for SpecBeyondKW.theorem_4_12
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T17:24:39.475072+00:00
-- url     : https://prove2.me/submissions/94ae0511-85ef-46ec-8a24-cd6865e231ae

import Mathlib
import Theorems.hex_8f.hex_39.Thm_SpecBeyondKW_theorem_4_8
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

/- Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1, pp. 30, 34–35.
Iris Ye formalized the statements on Prove2Me. We import the proved
Theorem 4.8 (bhiaibogf, 1185d498-9389-45fc-9a14-33841afa12c0).
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under
Alexander Richard Towell's direction. -/

namespace ObsRank

lemma count {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ} (hO : O.IsHermitian) :
    (Finset.univ.filter fun i => hO.eigenvalues i ≠ 0).card = O.rank := by
  rw [hO.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

lemma unit_col {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ} (hO : O.IsHermitian) (j : Fin d) :
    (∑ i, ‖hO.eigenvectorUnitary i j‖ ^ 2) = 1 := by
  simp_rw [hO.eigenvectorUnitary_apply]
  rw [← EuclideanSpace.norm_sq_eq, hO.eigenvectorBasis.norm_eq_one, one_pow]

end ObsRank

namespace ObsSum

lemma bound_sharp {d : ℕ} (x a b : Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, |b i| ≤ 432 * Real.sqrt (t * (a i + t))) :
    |∑ i, x i * b i| ≤ 432 * Real.sqrt (t * ((Finset.univ.filter fun i => x i ≠ 0).card : ℝ) *
         ((∑ i, x i ^ 2 * a i) + t * ∑ i, x i ^ 2)) := by
  classical
  let s := Finset.univ.filter fun i => x i ≠ 0
  let f : Fin d → ℝ := fun i => x i * b i
  have hs : s ⊆ Finset.univ := Finset.filter_subset _ _
  have hz (i : Fin d) (hi : i ∈ Finset.univ) (hni : i ∉ s) : f i = 0 := by
    have hx : x i = 0 := by
      by_contra hn
      exact hni (Finset.mem_filter.mpr ⟨hi,hn⟩)
    simp [f,hx]
  have he : ∑ i ∈ s, f i = ∑ i, f i := Finset.sum_subset hs hz
  have he2 : ∑ i ∈ s, f i ^ 2 = ∑ i, f i ^ 2 := by
    apply Finset.sum_subset hs
    intro i hi hni
    rw [hz i hi hni]
    norm_num
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, he, he2] at cs
  have hterm (i : Fin d) : f i ^ 2 ≤ 432^2*t*(x i^2*a i + t*x i^2) := by
    have hu := pow_le_pow_left₀ (abs_nonneg (b i)) (hb i) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg ht (add_nonneg (ha i) ht))] at hu
    calc
      f i ^ 2 = x i ^ 2 * b i ^ 2 := mul_pow _ _ _
      _ ≤ x i ^ 2 * (432 ^ 2 * (t * (a i + t))) :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by ring
  have hs2 : ∑ i, f i ^ 2 ≤ 432^2*t*((∑ i, x i^2*a i) + t*∑ i, x i^2) := by
    have ht_sum : t * ∑ i, x i ^ 2 = ∑ i, t * x i ^ 2 := by rw [Finset.mul_sum]
    rw [ht_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm i
  have hn : 0 ≤ t * (s.card : ℝ) * ((∑ i, x i^2*a i) + t*∑ i, x i^2) := by
    have hsum : 0 ≤ ∑ i, x i^2*a i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (ha i)
    positivity
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hn]
  calc
    _ ≤ (s.card : ℝ) * ∑ i, f i ^ 2 := cs
    _ ≤ (s.card : ℝ) * (432^2*t*((∑ i, x i^2*a i) + t*∑ i, x i^2)) :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    _ = _ := by ring

lemma bound {d : ℕ} (x a b : Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, |b i| ≤ 432 * Real.sqrt (t * (a i + t))) :
    |∑ i, x i * b i| ≤ 2 * 432 * Real.sqrt (t * ((Finset.univ.filter fun i => x i ≠ 0).card : ℝ) *
         ((∑ i, x i ^ 2 * a i) + t * ∑ i, x i ^ 2)) := by
  exact (bound_sharp x a b t ht ha hb).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

end ObsSum

namespace ObsTrace
variable {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ}

lemma expand (U : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (U * diagonal (fun i => (x i : ℂ)) * star U * A).trace.re =
    ∑ i, x i * (star (fun j => U j i) ⬝ᵥ A *ᵥ (fun j => U j i)).re := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1

lemma first (h : O.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ) :
    (O * A).trace.re = ∑ i, h.eigenvalues i *
      (star (fun j => h.eigenvectorUnitary j i) ⬝ᵥ A *ᵥ (fun j => h.eigenvectorUnitary j i)).re := by
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact expand _ h.eigenvalues A

lemma second (h : O.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ) :
    (O * O * A).trace.re = ∑ i, h.eigenvalues i ^ 2 *
      (star (fun j => h.eigenvectorUnitary j i) ⬝ᵥ A *ᵥ (fun j => h.eigenvectorUnitary j i)).re := by
  conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply]
  have hx : (fun i => (RCLike.ofReal ∘ h.eigenvalues) i *
      (RCLike.ofReal ∘ h.eigenvalues) i : Fin d → ℂ) =
      fun i => ((h.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    ext1 i
    simp [pow_two]
  rw [hx]
  exact expand _ (fun i => h.eigenvalues i ^ 2) A

lemma squares (h : O.IsHermitian) :
    (O * O).trace.re = ∑ i, h.eigenvalues i ^ 2 := by
  conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose,
    show (↑h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * h.eigenvectorUnitary = 1 from
      h.eigenvectorUnitary.property.1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp [pow_two]
end ObsTrace

namespace SpecBeyondKW

open MixedCloning.Optimal

lemma obs_single {d n : ℕ} {ρ R : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hrel : RelErr 432 n ρ R)
    (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.IsHermitian) :
    |rtr (O * (R - ρ))| ≤ 432 *
      Real.sqrt ((d / n : ℝ) * O.rank * (rtr (O * O * ρ) + (d / n : ℝ) * rtr (O * O))) := by
  let u (i : Fin d) : Fin d → ℂ := fun j => hO.eigenvectorUnitary j i
  have hn (i : Fin d) : 0 ≤ expect ρ (u i) :=
    (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg (u i))).1
  have h := ObsSum.bound_sharp hO.eigenvalues (fun i => expect ρ (u i))
    (fun i => expect (R - ρ) (u i)) (d / n) (by positivity) hn
    (fun i => hrel (u i) (ObsRank.unit_col hO i))
  rw [ObsRank.count hO] at h
  unfold rtr
  rw [ObsTrace.first hO, ObsTrace.second hO ρ, ObsTrace.squares hO]
  exact h

end SpecBeyondKW

open SpecBeyondKW MixedCloning.Optimal

theorem solution (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) :
    mixJoint d r n ψ₀ {p | ∀ O : Matrix (Fin d) (Fin d) ℂ, O.IsHermitian →
      |rtr (O * (mixEst n p.2 - ρ))| ≤ 2 * 432 *
        Real.sqrt ((d / n : ℝ) * O.rank * (rtr (O * O * ρ) + (d / n : ℝ) * rtr (O * O)))} ≥
      ENNReal.ofReal 0.99 := by
  refine le_trans (theorem_4_8 d r n hn hrd ρ hρ ψ₀ hψ₀) (measure_mono ?_)
  intro p hp O hO
  exact le_trans (obs_single hρ.1 hp O hO)
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
