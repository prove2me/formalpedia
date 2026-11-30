-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.designError_le_opNorm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:22.484314+00:00
-- url     : https://prove2.me/submissions/e9ab51c4-ebe1-4b5d-ac9c-837c0343fe6e

import Mathlib
import Definitions.hex_0e.hex_d4.Def_BrickworkPorterThomas_Convergence_Circuit
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
open MeasureTheory BrickworkPorterThomas.Convergence
open scoped ComplexConjugate ComplexOrder Matrix
namespace BPT_F4
open QAlgorithms QAlgorithms.IntrinsicLearning
theorem trace_cfc {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (f : ℝ → ℝ) : (cfc f A).trace = ∑ i, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  rfl
theorem traceNorm_eq_sum {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    traceNorm Z = ∑ i, √((Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues i) := by
  unfold traceNorm
  rw [trace_cfc (Matrix.isHermitian_conjTranspose_mul_self Z)]
  simp
theorem frob_eq {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    ∑ i, ∑ j, ‖Z i j‖ ^ 2 = ∑ i, (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues i := by
  have h := (Matrix.isHermitian_conjTranspose_mul_self Z).trace_eq_sum_eigenvalues
  have h2 : (Zᴴ * Z).trace = ((∑ i, ∑ j, ‖Z i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
  rw [h2] at h
  exact Complex.ofReal_injective (by rw [h]; push_cast; rfl)
theorem eig_nonneg {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) (i : n) :
    0 ≤ (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues i :=
  (Matrix.posSemidef_conjTranspose_mul_self Z).eigenvalues_nonneg i
theorem traceNorm_le_frob {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    traceNorm Z ≤ √(Fintype.card n : ℝ) * √(∑ i, ∑ j, ‖Z i j‖ ^ 2) := by
  rw [traceNorm_eq_sum, frob_eq, ← Real.sqrt_mul (by positivity)]
  set ev := (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues
  have hs : 0 ≤ ∑ i, √(ev i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hs]
  apply Real.sqrt_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(ev i)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  calc (∑ i, √(ev i)) ^ 2 ≤ (∑ i, √(ev i) ^ 2) * Fintype.card n := this
    _ = Fintype.card n * ∑ i, ev i := by
      rw [mul_comm]; congr 1
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (eig_nonneg Z i)
theorem frob_le_traceNorm {n : Type} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    √(∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ traceNorm Z := by
  rw [traceNorm_eq_sum, frob_eq]
  set ev := (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues
  have hs : 0 ≤ ∑ i, √(ev i) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hs]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ev i = ∑ i, √(ev i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (eig_nonneg Z i)).symm
    _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _
theorem mulVec_sq_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (w : ι → ℂ) :
    ∑ i, ‖(A.mulVec w) i‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 w)
  rw [Matrix.toEuclideanCLM_toLp] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa using h2
theorem block_bound (N k : ℕ) (ν : Measure (QMat N))
    (B : Matrix (Fin (Fintype.card (Fin k → Bits N))) (Fin (Fintype.card (Fin k → Bits N))) ℂ) :
    ∑ i, ∑ i', ‖((Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k) (kfoldEquiv N k)).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k).symm (kfoldEquiv N k).symm).toLinearMap) B i i'‖ ^ 2
      ≤ ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖ ^ 2 * ∑ i, ∑ i', ‖B i i'‖ ^ 2 := by
  set e := kfoldEquiv N k
  set Tm : Matrix ((Fin k → Bits N) × (Fin k → Bits N)) ((Fin k → Bits N) × (Fin k → Bits N)) ℂ :=
    Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2
  set w : (Fin k → Bits N) × (Fin k → Bits N) → ℂ := fun ab => B (e ab.1) (e ab.2)
  have hentry : ∀ i i', ((Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toLinearMap) B i i' =
      (Tm.mulVec w) (e.symm i, e.symm i') := by
    intro i i'
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      LinearMap.sub_apply, Matrix.sub_apply, Equiv.symm_symm, twirl, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Tm, w,
      ← Finset.sum_sub_distrib, sub_mul]
  simp_rw [hentry]
  have hL : ∑ i, ∑ i', ‖(Tm.mulVec w) (e.symm i, e.symm i')‖ ^ 2 =
      ∑ xy, ‖(Tm.mulVec w) xy‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    rw [Equiv.sum_comp e.symm (fun x => ∑ i', ‖(Tm.mulVec w) (x, e.symm i')‖ ^ 2)]
    exact Finset.sum_congr rfl fun x _ => Equiv.sum_comp e.symm (fun y => ‖(Tm.mulVec w) (x, y)‖ ^ 2)
  have hR : ∑ i, ∑ i', ‖B i i'‖ ^ 2 = ∑ ab, ‖w ab‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    rw [← Equiv.sum_comp e (fun i => ∑ i', ‖B i i'‖ ^ 2)]
    exact Finset.sum_congr rfl fun x _ => (Equiv.sum_comp e (fun y => ‖B (e x) y‖ ^ 2)).symm
  rw [hL, hR]
  exact mulVec_sq_le Tm w
theorem designError_le (N k : ℕ) (ν : Measure (QMat N)) :
    designError ν k ≤ (2 : ℝ) ^ (N * k) *
      ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖ := by
  set T := ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖ with hT
  have hT0 : 0 ≤ T := norm_nonneg _
  have hD : (Fintype.card (Fin k → Bits N) : ℝ) = (2 : ℝ) ^ (N * k) := by
    simp [Fintype.card_fun, pow_mul]
  unfold designError diamondNorm
  refine csSup_le ?_ ?_
  · exact ⟨_, 0, by simp [traceNorm, cfc_zero], rfl⟩
  rintro v ⟨X, hX, rfl⟩
  set Δ := ((Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k) (kfoldEquiv N k)).toLinearMap ∘ₗ
      (twirl ν k - twirl (haarLaw N) k) ∘ₗ
      (Matrix.reindexLinearEquiv ℂ ℂ (kfoldEquiv N k).symm (kfoldEquiv N k).symm).toLinearMap)
  set Y := idTensorSuperop (R := Fin (Fintype.card (Fin k → Bits N))) Δ X
  have hfrob : ∑ P, ∑ Q, ‖Y P Q‖ ^ 2 ≤ T ^ 2 * ∑ P, ∑ Q, ‖X P Q‖ ^ 2 := by
    have hY : ∀ P Q, Y P Q = Δ (Matrix.of fun i i' => X (P.1, i) (Q.1, i')) P.2 Q.2 := fun _ _ => rfl
    simp only [hY, Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.sum_comm]
    calc _ ≤ ∑ q, T ^ 2 * ∑ i, ∑ i', ‖X (p, i) (q, i')‖ ^ 2 :=
          Finset.sum_le_sum fun q _ => (block_bound N k ν (Matrix.of fun i i' => X (p, i) (q, i'))).trans_eq
            (by simp only [Matrix.of_apply, hT])
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  have hXf := frob_le_traceNorm X
  have hc : √(Fintype.card (Fin (Fintype.card (Fin k → Bits N)) × Fin (Fintype.card (Fin k → Bits N))) : ℝ)
      = (2 : ℝ) ^ (N * k) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hD, Real.sqrt_mul_self (by positivity)]
  calc traceNorm Y ≤ _ := traceNorm_le_frob Y
    _ ≤ (2 : ℝ) ^ (N * k) * (T * traceNorm X) := by
      rw [hc]
      gcongr
      calc √(∑ P, ∑ Q, ‖Y P Q‖ ^ 2) ≤ √(T ^ 2 * ∑ P, ∑ Q, ‖X P Q‖ ^ 2) := Real.sqrt_le_sqrt hfrob
        _ = T * √(∑ P, ∑ Q, ‖X P Q‖ ^ 2) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hT0]
        _ ≤ T * traceNorm X := by gcongr
    _ ≤ (2 : ℝ) ^ (N * k) * T := by
      gcongr
      calc T * traceNorm X ≤ T * 1 := by gcongr
        _ = T := mul_one T
end BPT_F4
open BrickworkPorterThomas.Convergence in
theorem solution (N k : ℕ) (ν : Measure (QMat N)) :
    designError ν k ≤ (2 : ℝ) ^ (N * k) *
      ‖Matrix.toEuclideanCLM (n := (Fin k → Bits N) × (Fin k → Bits N)) (𝕜 := ℂ)
        (Matrix.of fun xy ab => twirlCoeff ν k xy.1 xy.2 ab.1 ab.2 -
          twirlCoeff (haarLaw N) k xy.1 xy.2 ab.1 ab.2)‖ :=
  BPT_F4.designError_le N k ν
