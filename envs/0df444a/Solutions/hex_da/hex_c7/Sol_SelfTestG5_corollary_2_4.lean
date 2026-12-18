-- Prove2me | solution 1 for SelfTestG5.corollary_2_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:21:26.984208+00:00
-- url     : https://prove2.me/submissions/e3f6a4a4-b02f-437d-8c93-a62110bf286b

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Theorems.hex_a4.hex_ed.Thm_SelfTestG5_theorem_2_2

open Matrix
open scoped Kronecker

namespace W59

open SelfTestG5

noncomputable section

/-- The diagonal of `D` as a function. -/
def dval : Fin 5 → ℝ := ![2, 2, 2, 2, 1]

theorem psiStar_apply (i j : Fin 5) :
    psiStar (i, j) = if i = j then ((dval i / Real.sqrt 17 : ℝ) : ℂ) else 0 := by
  unfold psiStar
  by_cases h : i = j
  · subst h
    simp only [if_true]
    congr 2
    fin_cases i <;> simp [dval]
  · simp [h]

theorem star_psiStar : star psiStar = psiStar := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Pi.star_apply, psiStar_apply]
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

theorem wip_eq (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    wip x y a b = ∑ k, u x a k * dval k * v y b k := by
  unfold wip Dmat
  simp only [dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro k _
  have : (![2, 2, 2, 2, 1] : Fin 5 → ℝ) k = dval k := rfl
  rw [this]; ring

/-- `(A⋆ ⊗ B⋆) ψ⋆ = (u_xaᵀ D v_yb / √17) (u_xa ⊗ v_yb)`. -/
theorem ideal_mulVec (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    (Astar x a ⊗ₖ Bstar y b) *ᵥ psiStar =
      fun p => (((u x a p.1 * v y b p.2) * (wip x y a b / Real.sqrt 17) : ℝ) : ℂ) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [mulVec, dotProduct, kroneckerMap_apply, Astar, Bstar, map_apply,
    vecMulVec_apply]
  rw [Fintype.sum_prod_type]
  simp only [psiStar_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [wip_eq, Finset.sum_div, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- `⟨ψ⋆, f ⊗ g⟩ = Σ_k f_k D_kk g_k / √17` for real `f, g`. -/
theorem psiStar_dot_tensor (f g : Fin 5 → ℝ) (c : ℝ) :
    star psiStar ⬝ᵥ (fun p : Fin 5 × Fin 5 => (((f p.1 * g p.2) * c : ℝ) : ℂ)) =
      (((∑ k, f k * dval k * g k) / Real.sqrt 17 * c : ℝ) : ℂ) := by
  rw [star_psiStar]
  simp only [dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [psiStar_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_div, Finset.sum_mul]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- `⟨ψ⋆, (A⋆_xa ⊗ B⋆_yb) ψ⋆⟩ = p⋆(a, b | x, y)`. -/
theorem ideal_expectation (x : Fin 4) (y : Fin 3) (a b : Fin 5) :
    star psiStar ⬝ᵥ ((Astar x a ⊗ₖ Bstar y b) *ᵥ psiStar) = ((pStar x y a b : ℝ) : ℂ) := by
  rw [ideal_mulVec, psiStar_dot_tensor, ← wip_eq]
  congr 1
  unfold pStar
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hpos : Real.sqrt 17 ≠ 0 := by positivity
  field_simp
  rw [h17]

/-! ### Purifications, isometries and product vectors -/

theorem trace_partial {P ιE : Type} [Fintype P] [DecidableEq P] [Fintype ιE] [DecidableEq ιE]
    (Ω : P × ιE → ℂ) (X : Matrix P P ℂ) :
    Matrix.trace (WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)) * X) =
      star Ω ⬝ᵥ ((X ⊗ₖ (1 : Matrix ιE ιE ℂ)) *ᵥ Ω) := by
  unfold WildeQIT.partialTraceRight
  simp only [Matrix.trace, Matrix.diag, mul_apply, of_apply, vecMulVec_apply, dotProduct,
    mulVec, kroneckerMap_apply, one_apply, Pi.star_apply, Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e _
  apply Finset.sum_congr rfl; intro p' _
  ring

open scoped ComplexOrder MatrixOrder in
theorem exists_purification {P : Type} [Fintype P] [DecidableEq P]
    (ρ : Matrix P P ℂ) (hρ : ρ.PosSemidef) :
    ∃ Ω : P × P → ℂ, WildeQIT.partialTraceRight (Matrix.vecMulVec Ω (star Ω)) = ρ := by
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  refine ⟨fun q => star (K q.2 q.1), ?_⟩
  unfold WildeQIT.partialTraceRight
  ext p p'
  rw [hK]
  simp only [of_apply, vecMulVec_apply, Pi.star_apply, star_star, mul_apply, star_eq_conjTranspose,
    conjTranspose_apply]

def tensorGen {κA κB ιE : Type} (φ : Fin 5 × Fin 5 → ℂ) (χ : (κA × κB) × ιE → ℂ) :
    ((Fin 5 × κA) × (Fin 5 × κB)) × ιE → ℂ :=
  fun p => φ (p.1.1.1, p.1.2.1) * χ ((p.1.1.2, p.1.2.2), p.2)

theorem jointOp_tensorGen {κA κB ιE : Type} [Fintype κA] [DecidableEq κA] [Fintype κB]
    [DecidableEq κB] [Fintype ιE] [DecidableEq ιE]
    (X Y : Matrix (Fin 5) (Fin 5) ℂ) (φ : Fin 5 × Fin 5 → ℂ) (χ : (κA × κB) × ιE → ℂ) :
    jointOp (X ⊗ₖ (1 : Matrix κA κA ℂ)) (Y ⊗ₖ (1 : Matrix κB κB ℂ)) *ᵥ tensorGen φ χ =
      tensorGen ((X ⊗ₖ Y) *ᵥ φ) χ := by
  funext p
  obtain ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, e⟩ := p
  simp only [jointOp, tensorGen, mulVec, dotProduct, kroneckerMap_apply, one_apply,
    Fintype.sum_prod_type]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i' _
  apply Finset.sum_congr rfl; intro j' _
  ring

theorem tensorPsi_eq {κA κB ιE : Type} (χ : (κA × κB) × ιE → ℂ) :
    tensorPsi χ = tensorGen psiStar χ := rfl

theorem tensorGen_inner {κA κB ιE : Type} [Fintype κA] [Fintype κB] [Fintype ιE]
    (φ φ' : Fin 5 × Fin 5 → ℂ) (χ : (κA × κB) × ιE → ℂ) :
    star (tensorGen φ χ) ⬝ᵥ tensorGen φ' χ = (star φ ⬝ᵥ φ') * (star χ ⬝ᵥ χ) := by
  have h1 : (star φ ⬝ᵥ φ') * (star χ ⬝ᵥ χ) =
      ∑ q : (Fin 5 × Fin 5) × ((κA × κB) × ιE),
        star (φ q.1) * φ' q.1 * (star (χ q.2) * χ q.2) := by
    simp only [dotProduct, Pi.star_apply]
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [h1]
  let e : ((Fin 5 × κA) × (Fin 5 × κB)) × ιE ≃ (Fin 5 × Fin 5) × ((κA × κB) × ιE) :=
    (Equiv.prodCongr (Equiv.prodProdProdComm (Fin 5) κA (Fin 5) κB) (Equiv.refl ιE)).trans
      (Equiv.prodAssoc _ _ _)
  refine Fintype.sum_equiv e _ _ (fun q => ?_)
  obtain ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, c⟩ := q
  simp only [tensorGen, Pi.star_apply, star_mul', e, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodProdProdComm_apply, Equiv.refl_apply, Equiv.prodAssoc_apply, Prod.map]
  ring

theorem star_dot_self_of_vnorm {n : Type} [Fintype n] (χ : n → ℂ) (h : vnorm χ = 1) :
    star χ ⬝ᵥ χ = 1 := by
  unfold vnorm at h
  have hs : ∑ i, ‖χ i‖ ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ i, ‖χ i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
    have := Real.sq_sqrt h0
    rw [h] at this
    linarith
  have : star χ ⬝ᵥ χ = ((∑ i, ‖χ i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
  rw [this, hs]; simp

/-- An isometry preserves inner products. -/
theorem isometry_inner {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (W : Matrix m n ℂ) (hW : Wᴴ * W = 1) (a b : n → ℂ) :
    star (W *ᵥ a) ⬝ᵥ (W *ᵥ b) = star a ⬝ᵥ b := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hW, one_mulVec]

/-- `W_A ⊗ W_B ⊗ I_E` is an isometry. -/
theorem extractionMap_isometry {ιA ιB κA κB ιE : Type} [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype κA] [Fintype κB] [Fintype ιE] [DecidableEq ιE]
    (WA : Matrix (Fin 5 × κA) ιA ℂ) (WB : Matrix (Fin 5 × κB) ιB ℂ)
    (hA : IsIsometry WA) (hB : IsIsometry WB) :
    (extractionMap ιE WA WB)ᴴ * extractionMap ιE WA WB = 1 := by
  unfold extractionMap
  unfold IsIsometry at hA hB
  rw [conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, hA, hB, conjTranspose_one, one_mul, one_kronecker_one,
    one_kronecker_one]

end

end W59

open SelfTestG5

/-- **Corollary 2.4 (Unique perfect correlation)** (arXiv:2609.24349v1, p. 4). Every perfect
finite-dimensional strategy for `G5` realizes `p(a, b | x, y) = Tr[ρ (M_{a|x} ⊗ N_{b|y})]
= p⋆(a, b | x, y) = |u_xaᵀ D v_yb|² / 17` for all `x, y, a, b`. -/
theorem solution (S : SelfTestG5.QPR.Strategy G5) (hS : S.winProbability = 1) :
    ∀ x y a b, Matrix.trace (S.state.matrix *
        ((S.aliceMeasurement x).effect a ⊗ₖ (S.bobMeasurement y).effect b)) =
      ((pStar x y a b : ℝ) : ℂ) := by
  intro x y a b
  obtain ⟨kA, kB, WA, WB, hWA, hWB, hmain⟩ := theorem_2_2 S hS
  obtain ⟨Ω, hΩ⟩ := W59.exists_purification S.state.matrix S.state.positive
  obtain ⟨χ, hχ, h0, -, -, hjoint⟩ := hmain (S.Alice × S.Bob) Ω hΩ
  have hW := W59.extractionMap_isometry (ιE := S.Alice × S.Bob) WA WB hWA hWB
  rw [← hΩ, W59.trace_partial]
  have hj : ((S.aliceMeasurement x).effect a ⊗ₖ (S.bobMeasurement y).effect b) ⊗ₖ
      (1 : Matrix (S.Alice × S.Bob) (S.Alice × S.Bob) ℂ) =
      jointOp ((S.aliceMeasurement x).effect a) ((S.bobMeasurement y).effect b) := rfl
  rw [hj, ← W59.isometry_inner _ hW, h0, hjoint x a y b, W59.tensorPsi_eq,
    W59.jointOp_tensorGen, W59.tensorGen_inner, W59.ideal_expectation,
    W59.star_dot_self_of_vnorm χ hχ, mul_one]
