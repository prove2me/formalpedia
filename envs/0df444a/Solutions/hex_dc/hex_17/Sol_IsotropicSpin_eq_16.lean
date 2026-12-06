-- Prove2me | solution 1 for IsotropicSpin.eq_16
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:11:49.272236+00:00
-- url     : https://prove2.me/submissions/35bc1dff-38d0-444c-9c91-d5eab3489a5a

import Mathlib
import Definitions.hex_18.hex_e6.Def_WHAdditivity_Renyi_Model
import Definitions.hex_79.hex_5e.Def_IsotropicSpin_spinOne
import Definitions.hex_d9.hex_48.Def_IsotropicSpin_omega

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
namespace IsotropicSpin

/-- **The operator-norm bound on `Ω` (16)**, Alicki, arXiv:quant-ph/0402080v1, eq. (16) and the
sentence before it, p. 2: for every unit vector `φ ∈ ℂ³`, the matrix `Ω` of (15) (for `Λ₁`) is a
positive semidefinite `3 × 3` matrix with trace one, and its operator norm satisfies `‖Ω‖ ≤ 1/2`.

**Formalization Note** Corrected: the page's "positively defined" (positive definite) is false
for every unit `φ`, and the statement says positive semidefinite. At `φ = |+1⟩`,
`Λ₁(|φ⟩⟨φ|) = diag(1/2, 1/2, 0)`, and `Ω` has the same nonzero spectrum by (15) with trace one,
so its spectrum is `(1/2, 1/2, 0)`. `‖·‖` is the operator norm
induced by the Euclidean norm (`Matrix.Norms.L2Operator`). -/

theorem _root_.solution (φ : Fin 3 → ℂ) (hφ : WHAdditivity.Renyi.IsUnitVector φ) :
    (omega φ).PosSemidef ∧ (omega φ).trace = 1 ∧ ‖omega φ‖ ≤ 1 / 2 := by
  classical
  let a : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let v : Fin 3 → ℂ := ![-a * star (φ 0-φ 2), Complex.I * a * star (φ 0+φ 2),star (φ 1)]
  let R := Matrix.vecMulVec v (star v)
  let P := (1 : Matrix (Fin 3) (Fin 3) ℂ) - R
  have az : a^2 = 1/2 := by
    dsimp [a]; rw [inv_pow,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have ca : star a = a := by simp [a,Complex.star_def]
  have ci : star Complex.I = -Complex.I := by simp [Complex.star_def]
  have ii := Complex.I_sq
  have un : star (φ 0)*φ 0 + star (φ 1)*φ 1 + star (φ 2)*φ 2 = 1 := by
    have h := congrArg Complex.ofReal hφ; simpa [WHAdditivity.Renyi.IsUnitVector,Fin.sum_univ_three,Complex.normSq_eq_conj_mul_self,add_assoc,Complex.star_def] using h
  change (starRingEnd ℂ) a = a at ca
  simp only [←starRingEnd_apply] at un
  have vv : star v ⬝ᵥ v = 1 := by
    simp [v,dotProduct,Fin.sum_univ_three,star_mul,star_neg,star_sub,star_add,ca,ci, map_inv₀]
    try simp only [ca]
    ring_nf; simp only [az,ii]; linear_combination un
  have id : omega φ = (1/2 : ℂ) • P := by
    ext i j
    change omega φ i j = (1/2 : ℂ)*((1 : Matrix (Fin 3) (Fin 3) ℂ) i j - v i * star (v j))
    fin_cases i <;> fin_cases j <;>
      simp [omega,spinOne,v,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.one_apply,star_mul,star_sub,star_add,ca,ci,map_inv₀] <;> first | grind only | (simp only [←show a = (Real.sqrt 2 : ℂ)⁻¹ from rfl,ca]; ring_nf; simp only [az,ii]; linear_combination un)
  have rr : R*R = R := by simp [R,Matrix.vecMulVec_mul_vecMulVec,vv]
  have rh : Rᴴ = R := by simp [R,Matrix.conjTranspose_vecMulVec]
  have ph : Pᴴ = P := by simp [P,rh]
  have pp : P*P = P := by simp [P,sub_mul,mul_sub,rr]
  have ps : P.PosSemidef := by simpa [ph,pp] using Matrix.posSemidef_conjTranspose_mul_self P
  have tr : R.trace = 1 := by rw [Matrix.trace_vecMulVec,dotProduct_comm]; exact vv
  rw [id]
  refine ⟨ps.smul (show (0 : ℂ) ≤ 1/2 by rw [Complex.nonneg_iff]; norm_num),?_,?_⟩
  · simp [Matrix.trace_smul,P,Matrix.trace_sub,tr,Matrix.trace_one]; norm_num
  · have eq := CStarRing.norm_star_mul_self (x:=P); change ‖Pᴴ * P‖ = _ at eq; rw [ph,pp] at eq
    rw [norm_smul]; norm_num; nlinarith [norm_nonneg P,sq_nonneg (‖P‖-1)]

end IsotropicSpin
