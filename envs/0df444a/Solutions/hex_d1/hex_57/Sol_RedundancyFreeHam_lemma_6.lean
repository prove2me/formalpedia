-- Prove2me | solution 1 for RedundancyFreeHam.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:09:18.397832+00:00
-- url     : https://prove2.me/submissions/a513f143-9cb9-4fd7-93b0-ee51d405959b

import Mathlib
import Definitions.hex_a8.hex_20.Def_RedundancyFreeHam_FeiguinKlich

open Matrix

open RedundancyFreeHam

namespace P2M_RF6

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

lemma re_star_self_eq (v : κ → ℂ) : (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (v i) := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

lemma re_star_self_nonneg (v : κ → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [re_star_self_eq]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

lemma star_self_re_zero (v : κ → ℂ) (h : (star v ⬝ᵥ v).re = 0) : v = 0 := by
  rw [re_star_self_eq] at h
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (v i))).mp h i
    (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp this

lemma quad_conj (B : Matrix κ κ ℂ) (ψ : κ → ℂ) :
    star ψ ⬝ᵥ ((Bᴴ * B) *ᵥ ψ) = star (B *ᵥ ψ) ⬝ᵥ (B *ᵥ ψ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, Matrix.star_mulVec]

lemma adj_dot (A : Matrix κ κ ℂ) (x v : κ → ℂ) : star x ⬝ᵥ (A *ᵥ v) = star (Aᴴ *ᵥ x) ⬝ᵥ v := by
  rw [Matrix.star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]

lemma norm_inner_bound (A : Matrix κ κ ℂ) (v : κ → ℂ) :
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ opNorm A * (star v ⬝ᵥ v).re := by
  have e1 : star v ⬝ᵥ (A *ᵥ v) = inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ κ)
      (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) A (WithLp.toLp 2 v)) := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have e2 : (star v ⬝ᵥ v).re = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, re_star_self_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_norm_sq]
  rw [e1, e2]
  calc ‖inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ κ) (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) A (WithLp.toLp 2 v))‖
      ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ *
          ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) A (WithLp.toLp 2 v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ *
          (opNorm A * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact ContinuousLinearMap.le_opNorm _ _
    _ = opNorm A * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ ^ 2 := by ring

theorem gen6 (P Q : Matrix κ κ ℂ) (Δ : ℝ) (hΔ : 0 < Δ)
    (hspec : ∀ μ ∈ spectrum ℂ (Pᴴ * P + Qᴴ * Q), μ ≠ 0 → Δ ≤ μ.re) (ψ : κ → ℂ) :
    -(1 / Δ) * opNorm (Pᴴ * (P * (Qᴴ * Q) - Qᴴ * Q * P)) *
        (star ψ ⬝ᵥ ((Pᴴ * P + Qᴴ * Q) *ᵥ ψ)).re ≤
      (star ψ ⬝ᵥ ((Pᴴ * P * (Qᴴ * Q)) *ᵥ ψ)).re := by
  set K := Pᴴ * P + Qᴴ * Q with hKdef
  set A := Pᴴ * (P * (Qᴴ * Q) - Qᴴ * Q * P) with hAdef
  have hKH : K.IsHermitian :=
    (isHermitian_conjTranspose_mul_self P).add (isHermitian_conjTranspose_mul_self Q)
  have hsplit : Pᴴ * P * (Qᴴ * Q) = (Q * P)ᴴ * (Q * P) + A := by
    rw [hAdef, conjTranspose_mul, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  have h1 : (star ψ ⬝ᵥ ((Pᴴ * P * (Qᴴ * Q)) *ᵥ ψ)).re =
      (star ((Q * P) *ᵥ ψ) ⬝ᵥ ((Q * P) *ᵥ ψ)).re + (star ψ ⬝ᵥ (A *ᵥ ψ)).re := by
    rw [hsplit, add_mulVec, dotProduct_add, Complex.add_re, quad_conj]
  have h1' : 0 ≤ (star ((Q * P) *ᵥ ψ) ⬝ᵥ ((Q * P) *ᵥ ψ)).re := re_star_self_nonneg _
  have hker : ∀ φ : κ → ℂ, K *ᵥ φ = 0 → P *ᵥ φ = 0 ∧ Q *ᵥ φ = 0 := by
    intro φ hφ
    have h0 : star φ ⬝ᵥ (K *ᵥ φ) = 0 := by rw [hφ, dotProduct_zero]
    rw [hKdef, add_mulVec, dotProduct_add, quad_conj, quad_conj] at h0
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.zero_re] at hre
    have a1 := re_star_self_nonneg (P *ᵥ φ)
    have a2 := re_star_self_nonneg (Q *ᵥ φ)
    exact ⟨star_self_re_zero _ (by linarith), star_self_re_zero _ (by linarith)⟩
  -- spectral decomposition
  have hspecK := hKH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspecK
  set U : Matrix κ κ ℂ := (hKH.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  set lam := hKH.eigenvalues with hlam
  set Dm : Matrix κ κ ℂ := diagonal (RCLike.ofReal ∘ lam) with hDm
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hstarU : star U = Uᴴ := rfl
  set y := star U *ᵥ ψ with hy
  set y0 : κ → ℂ := fun k => if lam k = 0 then y k else 0 with hy0
  set y1 : κ → ℂ := fun k => if lam k = 0 then 0 else y k with hy1
  set ψ0 := U *ᵥ y0 with hψ0
  set ψ1 := U *ᵥ y1 with hψ1
  have hψ : ψ = ψ0 + ψ1 := by
    have : y0 + y1 = y := by
      funext k
      simp only [Pi.add_apply, hy0, hy1]
      split_ifs <;> simp
    rw [hψ0, hψ1, ← mulVec_add, this, hy, mulVec_mulVec, hUU', one_mulVec]
  have hD0 : Dm *ᵥ y0 = 0 := by
    funext k
    rw [hDm, mulVec_diagonal, Pi.zero_apply, hy0]
    simp only [Function.comp_apply]
    split_ifs with h
    · rw [h]; simp
    · simp
  have hUy : ∀ v, star U *ᵥ (U *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hUU, one_mulVec]
  have hK0 : K *ᵥ ψ0 = 0 := by
    rw [hspecK, hψ0, ← mulVec_mulVec, ← mulVec_mulVec, hUy, hD0, mulVec_zero]
  obtain ⟨hP0, hQ0⟩ := hker ψ0 hK0
  have hA0' : ∀ v, star ψ0 ⬝ᵥ (A *ᵥ v) = 0 := by
    intro v
    rw [adj_dot]
    have : Aᴴ *ᵥ ψ0 = 0 := by
      rw [hAdef, conjTranspose_mul, conjTranspose_conjTranspose, ← mulVec_mulVec, hP0, mulVec_zero]
    rw [this, star_zero, zero_dotProduct]
  have hA0 : A *ᵥ ψ0 = 0 := by
    rw [hAdef, ← mulVec_mulVec, Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hQ0, hP0, mulVec_zero, mulVec_zero, mulVec_zero, sub_zero, mulVec_zero]
  have hAψ : star ψ ⬝ᵥ (A *ᵥ ψ) = star ψ1 ⬝ᵥ (A *ᵥ ψ1) := by
    rw [hψ, mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, hA0', hA0', hA0,
      dotProduct_zero]
    simp
  have hUdot : ∀ a b : κ → ℂ, star (U *ᵥ a) ⬝ᵥ (U *ᵥ b) = star a ⬝ᵥ b := by
    intro a b
    rw [adj_dot, mulVec_mulVec, ← hstarU, hUU, one_mulVec]
  have hKψ : star ψ ⬝ᵥ (K *ᵥ ψ) = star y1 ⬝ᵥ (Dm *ᵥ y1) := by
    rw [hψ, mulVec_add, hK0, zero_add, star_add, add_dotProduct, adj_dot K ψ0, hKH.eq, hK0, star_zero,
      zero_dotProduct, zero_add, hspecK, hψ1, ← mulVec_mulVec, ← mulVec_mulVec, hUy, hUdot]
  have hnorm1 : (star ψ1 ⬝ᵥ ψ1).re = (star y1 ⬝ᵥ y1).re := by rw [hψ1, hUdot]
  -- lower bound on the K-form
  have hlam_ge : ∀ k, lam k ≠ 0 → Δ ≤ lam k := by
    intro k hk
    have hmem : (lam k : ℂ) ∈ spectrum ℂ K := by
      have := hKH.eigenvalues_mem_spectrum_real k
      exact (spectrum.algebraMap_mem_iff ℂ).mpr this
    have := hspec (lam k : ℂ) hmem (by exact_mod_cast hk)
    simpa using this
  have hKbound : Δ * (star y1 ⬝ᵥ y1).re ≤ (star y1 ⬝ᵥ (Dm *ᵥ y1)).re := by
    rw [re_star_self_eq, Finset.mul_sum]
    have : (star y1 ⬝ᵥ (Dm *ᵥ y1)).re = ∑ k, lam k * Complex.normSq (y1 k) := by
      simp only [hDm, mulVec_diagonal, dotProduct, Pi.star_apply, Function.comp_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, show (RCLike.ofReal (lam k) : ℂ) = (lam k : ℂ) from rfl]
      rw [show (starRingEnd ℂ) (y1 k) * ((lam k : ℂ) * y1 k) = (lam k : ℂ) * ((starRingEnd ℂ) (y1 k) * y1 k) by ring,
        ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [this]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : lam k = 0
    · have : y1 k = 0 := by simp [hy1, hk]
      rw [this, Complex.normSq_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hlam_ge k hk) (Complex.normSq_nonneg _)
  -- bound on the A-form
  have hAbound : -(opNorm A * (star ψ1 ⬝ᵥ ψ1).re) ≤ (star ψ1 ⬝ᵥ (A *ᵥ ψ1)).re := by
    have h := norm_inner_bound A ψ1
    have h2 := Complex.abs_re_le_norm (star ψ1 ⬝ᵥ (A *ᵥ ψ1))
    have h3 := neg_abs_le (star ψ1 ⬝ᵥ (A *ᵥ ψ1)).re
    linarith
  have hAnn : 0 ≤ opNorm A := norm_nonneg _
  have hs : 0 ≤ (star y1 ⬝ᵥ y1).re := re_star_self_nonneg _
  rw [h1, hAψ, hKψ]
  rw [hnorm1] at hAbound
  have key : opNorm A * (star y1 ⬝ᵥ y1).re ≤ (1 / Δ) * opNorm A * (star y1 ⬝ᵥ (Dm *ᵥ y1)).re := by
    have : opNorm A * (star y1 ⬝ᵥ y1).re = (1 / Δ) * opNorm A * (Δ * (star y1 ⬝ᵥ y1).re) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hKbound (by positivity)
  linarith

end P2M_RF6

open P2M_RF6

/-- **Lemma 6** (arXiv:2610.03697v1, Eq. (82), p. 24). For `i ≠ j` and any `Δ > 0` bounding the
nonzero eigenvalues of `h^fk_i(β) + h^fk_j(β)` from below (such as the `Δ` of Lemma 5),
`h^fk_i h^fk_j ≥ −(1/Δ) ‖𝒫_i(β)†[𝒫_i(β), h^fk_j(β)]‖ (h^fk_i + h^fk_j)` in the sense of quadratic
forms: for every vector `ψ`,
`Re⟨ψ, h_i h_j ψ⟩ ≥ −(1/Δ) ‖𝒫_i†[𝒫_i, h_j]‖ ⟨ψ, (h_i + h_j) ψ⟩`. -/
theorem solution (n D d : ℕ) (G : SimpleGraph (Fin n))
    (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (hadm : FKAdmissible G d O)
    (β : ℝ) (i j : Fin n) (hij : i ≠ j) (Δ : ℝ) (hΔ : 0 < Δ)
    (hspec : ∀ μ ∈ spectrum ℂ (fkH G O β i + fkH G O β j), μ ≠ 0 → Δ ≤ μ.re)
    (ψ : (Fin n → Fin D) × (Fin n → Fin D) → ℂ) :
    -(1 / Δ) * opNorm ((fkP G O β i)ᴴ * (fkP G O β i * fkH G O β j - fkH G O β j * fkP G O β i)) *
        (star ψ ⬝ᵥ ((fkH G O β i + fkH G O β j) *ᵥ ψ)).re ≤
      (star ψ ⬝ᵥ ((fkH G O β i * fkH G O β j) *ᵥ ψ)).re :=
  gen6 (fkP G O β i) (fkP G O β j) Δ hΔ hspec ψ
