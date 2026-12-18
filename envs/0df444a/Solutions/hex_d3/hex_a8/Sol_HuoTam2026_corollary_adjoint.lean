-- Prove2me | solution 1 for HuoTam2026.corollary_adjoint
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:28:54.866481+00:00
-- url     : https://prove2.me/submissions/642e3ec5-34e4-4abe-8226-5efa8e5321f5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Theorems.hex_c4.hex_2c.Thm_HuoTam2026_lin_zhang_conjecture

open HuoTam2026 Matrix
open scoped ComplexOrder

private lemma isStrictContraction_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : IsStrictContraction X) : IsStrictContraction Xᴴ := by
  unfold IsStrictContraction at hX ⊢
  rw [Matrix.conjTranspose_conjTranspose]
  set B : Matrix n n ℂ := 1 - Xᴴ * X
  have hB : B.PosDef := hX
  have hU : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  set M : Matrix n n ℂ := 1 + X * B⁻¹ * Xᴴ
  have hBM : (1 - X * Xᴴ) * M = 1 := by
    have hBmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hU
    calc (1 - X * Xᴴ) * M
        = (1 - X * Xᴴ) + (1 - X * Xᴴ) * (X * B⁻¹ * Xᴴ) := by rw [mul_add, mul_one]
      _ = (1 - X * Xᴴ) + X * (B * B⁻¹) * Xᴴ := by
          congr 1
          dsimp [B]
          simp only [sub_mul, one_mul, mul_sub, Matrix.mul_assoc]
      _ = (1 - X * Xᴴ) + X * 1 * Xᴴ := by rw [hBmul]
      _ = 1 := by simp
  have hM : M.PosDef := by
    have hBinv : B⁻¹.PosDef := hB.inv
    have hXB : (X * B⁻¹ * Xᴴ).PosSemidef := by
      simpa [Matrix.mul_assoc] using hBinv.posSemidef.mul_mul_conjTranspose_same X
    exact Matrix.PosDef.one.add_posSemidef hXB
  have hMinv : M⁻¹ = 1 - X * Xᴴ := Matrix.inv_eq_left_inv hBM
  rw [← hMinv]
  exact hM.inv

private lemma prod_singVal_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (f : ℝ → ℝ) :
    ∏ k, f (singVal Xᴴ k) = ∏ k, f (singVal X k) := by
  have h1 : (Xᴴᴴ * Xᴴ).IsHermitian := isHermitian_conjTranspose_mul_self Xᴴ
  have h2 : (Xᴴ * X).IsHermitian := isHermitian_conjTranspose_mul_self X
  have hcp : (Xᴴᴴ * Xᴴ).charpoly = (Xᴴ * X).charpoly := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.charpoly_mul_comm X Xᴴ
  have hroots :
      Multiset.map (fun k => (h1.eigenvalues k : ℂ)) Finset.univ.val =
        Multiset.map (fun k => (h2.eigenvalues k : ℂ)) Finset.univ.val := by
    have hc1 := h1.charpoly_eq
    have hc2 := h2.charpoly_eq
    have hprod :
        ((Multiset.map (fun k => (h1.eigenvalues k : ℂ)) Finset.univ.val).map
          (fun r => Polynomial.X - Polynomial.C r)).prod =
        ((Multiset.map (fun k => (h2.eigenvalues k : ℂ)) Finset.univ.val).map
          (fun r => Polynomial.X - Polynomial.C r)).prod := by
      rw [Multiset.map_map, Multiset.map_map]
      simp only [Function.comp_def, ← Finset.prod_eq_multiset_prod]
      trans (Xᴴᴴ * Xᴴ).charpoly
      · exact hc1.symm
      · exact hcp.trans hc2
    have hr := congrArg Polynomial.roots hprod
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hr
  have hre := congrArg (Multiset.map (fun z : ℂ => f (Real.sqrt z.re))) hroots
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hre
  have hp := congrArg Multiset.prod hre
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map, Function.comp_def, singVal] using hp

theorem solution {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (w : Fin m → ℝ) (Z : Fin m → Matrix n n ℂ) (h : WeightedFamily w Z) :
    (det (1 - wSecondAdj w Z)).re / Complex.normSq (det (1 - wMean w Z)) ≤
        ∏ i, ∏ k, ((1 + singVal (Z i) k) / (1 - singVal (Z i) k)) ^ (w i) ∧
      ((det (1 - wSecondAdj w Z)).re / Complex.normSq (det (1 - wMean w Z)) =
          ∏ i, ∏ k, ((1 + singVal (Z i) k) / (1 - singVal (Z i) k)) ^ (w i) ↔
        ∃ A : Matrix n n ℂ, A.PosSemidef ∧ ∀ i, Z i = A) := by
  let Z' : Fin m → Matrix n n ℂ := fun i => (Z i)ᴴ
  have h' : WeightedFamily w Z' :=
    { pos := h.pos
      sum_one := h.sum_one
      contr := fun i => isStrictContraction_conjTranspose (h.contr i) }
  have hlz := lin_zhang_conjecture w Z' h'
  have hS : wSecond w Z' = wSecondAdj w Z := by
    unfold wSecond wSecondAdj
    simp only [Z', Matrix.conjTranspose_conjTranspose]
  have hW : wMean w Z' = (wMean w Z)ᴴ := by
    unfold wMean
    simp only [Z', Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
  have hR : ratioR w Z' = (det (1 - wSecondAdj w Z)).re / Complex.normSq (det (1 - wMean w Z)) := by
    unfold ratioR
    rw [hS, hW]
    have hdet : (1 - (wMean w Z)ᴴ).det = star (1 - wMean w Z).det := by
      rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [hdet, Complex.star_def, Complex.normSq_conj]
  have hP :
      (∏ i, ∏ k, ((1 + singVal (Z' i) k) / (1 - singVal (Z' i) k)) ^ (w i)) =
        ∏ i, ∏ k, ((1 + singVal (Z i) k) / (1 - singVal (Z i) k)) ^ (w i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact prod_singVal_conjTranspose (Z i) (fun s => ((1 + s) / (1 - s)) ^ (w i))
  rw [hR, hP] at hlz
  refine ⟨hlz.1, hlz.2.trans ?_⟩
  constructor
  · rintro ⟨A, hA, hZA⟩
    refine ⟨A, hA, fun i => ?_⟩
    have hi := congrArg Matrix.conjTranspose (hZA i)
    simpa [Z', Matrix.conjTranspose_conjTranspose, hA.isHermitian.eq] using hi
  · rintro ⟨A, hA, hZA⟩
    refine ⟨A, hA, fun i => ?_⟩
    simp [Z', hZA i, hA.isHermitian.eq]
