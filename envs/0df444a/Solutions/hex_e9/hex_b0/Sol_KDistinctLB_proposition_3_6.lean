-- Prove2me | solution 1 for KDistinctLB.proposition_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:45:41.304486+00:00
-- url     : https://prove2.me/submissions/78cac181-2e91-4a6f-baeb-24fbcef862b7

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

open Classical

open KDistinctLB

open scoped Kronecker

namespace KD36

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma app_liftA {ι κ α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (K : Matrix κ ι ℂ)
    (v : EuclideanSpace ℂ (ι × α)) (j : κ) (a : α) :
    app (liftA K) v (j, a) = ∑ x, K j x * v (x, a) := by
  rw [app_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma app_onA {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (U : Matrix α α ℂ)
    (v : EuclideanSpace ℂ (ι × α)) (x : ι) (a : α) :
    app (onA U) v (x, a) = ∑ a', U a a' * v (x, a') := by
  rw [app_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl (fun a' _ => ?_)
    simp [onA, Matrix.kroneckerMap_apply, Matrix.one_apply]
  · intro x' _ hx'
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    simp [onA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hx']
  · simp

lemma app_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (v : EuclideanSpace ℂ ι)
    (p : ι) : app (Matrix.diagonal d) v p = d p * v p := by
  rw [app_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

lemma oracle_eq (x : Inp n q) :
    (oracle x : Matrix (Reg n q W) (Reg n q W) ℂ) =
      Matrix.diagonal (fun p : Reg n q W => zeta q (p.1.2 * x p.1.1)) := by
  unfold oracle SelectiveDPT.phaseOracle
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  simp [zeta]

lemma st_succ_apply (A : QueryAlg n q W R) (x : Inp n q) (t : ℕ) (a : Reg n q W) :
    A.st x (t + 1) a = zeta q (a.1.2 * x a.1.1) *
      ∑ a', (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ) a a' * A.st x t a' := by
  show app (oracle x) (app (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ) (A.st x t)) a = _
  rw [oracle_eq, app_diag, app_apply]

lemma psi_apply (A : QueryAlg n q W R) :
    ∀ t (x : Inp n q) (a : Reg n q W),
      A.psi t (x, a) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * A.st x t a := by
  intro t
  induction t with
  | zero =>
    intro x a
    simp [QueryAlg.psi, QueryAlg.unifInit, QueryAlg.st]
  | succ t ih =>
    intro x a
    show app combOracleX (app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (A.psi t)) (x, a) = _
    rw [combOracleX, app_diag, app_onA, st_succ_apply]
    simp only [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    ring

lemma psi'_apply (A : QueryAlg n q W R) (t : ℕ) (x : Inp n q) (a : Reg n q W) :
    A.psi' t (x, a) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * A.st' x t a := by
  show app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (A.psi t) (x, a) = _
  rw [app_onA, QueryAlg.st', app_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [psi_apply]
  ring

end KD36

namespace KD36

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma runY_apply (P : HiddenProblem n q M I R) (A : QueryAlg n q W R) (w : I → ℂ) :
    ∀ t (j : I) (a : Reg n q W),
      P.runY A (WithLp.toLp 2 fun p : I × Reg n q W => w p.1 * A.init p.2) t (j, a) =
        w j * A.st (P.str j) t a := by
  intro t
  induction t with
  | zero =>
    intro j a
    simp [HiddenProblem.runY, QueryAlg.st]
  | succ t ih =>
    intro j a
    show app (P.combOracleY (W := W)) (app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ))
      (P.runY A _ t)) (j, a) = _
    rw [HiddenProblem.combOracleY, app_diag, app_onA, st_succ_apply]
    simp only [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    ring

lemma runY'_apply (P : HiddenProblem n q M I R) (A : QueryAlg n q W R) (w : I → ℂ) (t : ℕ)
    (j : I) (a : Reg n q W) :
    P.runY' A (WithLp.toLp 2 fun p : I × Reg n q W => w p.1 * A.init p.2) t (j, a) =
      w j * A.st' (P.str j) t a := by
  show app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (P.runY A _ t) (j, a) = _
  rw [app_onA, QueryAlg.st', app_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [runY_apply]
  ring

lemma sqrt_qn_ne : ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) ≠ 0 := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  have : 0 < Real.sqrt ((q : ℝ) ^ n) := Real.sqrt_pos.mpr (pow_pos hq n)
  exact_mod_cast this.ne'

lemma qn_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n

/-- `Υ` applied to a uniform superposition. -/
lemma liftUps_apply (P : HiddenProblem n q M I R) (v : EuclideanSpace ℂ (Inp n q × Reg n q W))
    (f : Inp n q → Reg n q W → ℂ)
    (hv : ∀ x a, v (x, a) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * f x a) (j : I) (a : Reg n q W) :
    app (liftA P.Ups) v (j, a) = ((Real.sqrt (P.prob j) : ℝ) : ℂ) * f (P.str j) a := by
  rw [app_liftA]
  simp only [HiddenProblem.Ups, hv, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rw [Real.sqrt_mul qn_nonneg, Complex.ofReal_mul]
  have h := (sqrt_qn_ne (q := q) (n := n))
  field_simp

lemma liftUpsT_apply (P : HiddenProblem n q M I R) (μ : M)
    (v : EuclideanSpace ℂ (Inp n q × Reg n q W)) (f : Inp n q → Reg n q W → ℂ)
    (hv : ∀ x a, v (x, a) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * f x a) (j : I) (a : Reg n q W) :
    app (liftA (P.UpsT μ)) v (j, a) =
      (if P.typ j = μ then ((Real.sqrt (P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0) *
        f (P.str j) a := by
  rw [app_liftA]
  by_cases hj : P.typ j = μ
  · simp only [HiddenProblem.UpsT, hj, true_and, hv, ite_mul, zero_mul, if_true]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [mul_div_assoc, Real.sqrt_mul qn_nonneg, Complex.ofReal_mul]
    have h := (sqrt_qn_ne (q := q) (n := n))
    field_simp
  · simp [HiddenProblem.UpsT, hj]

lemma initYT_eq (P : HiddenProblem n q M I R) (A : QueryAlg n q W R) (μ : M) :
    P.initYT A μ = WithLp.toLp 2 fun p : I × Reg n q W =>
      (if P.typ p.1 = μ then ((Real.sqrt (P.prob p.1 / P.typeProb μ) : ℝ) : ℂ) else 0) *
        A.init p.2 := by
  ext p
  simp only [HiddenProblem.initYT, PiLp.toLp_apply]
  split_ifs <;> simp

end KD36

open KD36 in
theorem solution {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M]
    [Fintype I] [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (A : QueryAlg n q W R) (μ : M) (t : ℕ) :
    app (liftA P.Ups) (A.psi t) = P.runY A (P.initY A) t ∧
    app (liftA (P.UpsT μ)) (A.psi t) = P.runY A (P.initYT A μ) t ∧
    app (liftA P.Ups) (A.psi' t) = P.runY' A (P.initY A) t ∧
    app (liftA (P.UpsT μ)) (A.psi' t) = P.runY' A (P.initYT A μ) t ∧
    app (liftA P.Ups) (A.psi t) = WithLp.toLp 2 (fun p : I × Reg n q W =>
      ((Real.sqrt (P.prob p.1) : ℝ) : ℂ) * A.st (P.str p.1) t p.2) ∧
    app (liftA (P.UpsT μ)) (A.psi t) = WithLp.toLp 2 (fun p : I × Reg n q W =>
      if P.typ p.1 = μ then
        ((Real.sqrt (P.prob p.1 / P.typeProb μ) : ℝ) : ℂ) * A.st (P.str p.1) t p.2 else 0) ∧
    app (liftA P.Ups) (A.psi' t) = WithLp.toLp 2 (fun p : I × Reg n q W =>
      ((Real.sqrt (P.prob p.1) : ℝ) : ℂ) * A.st' (P.str p.1) t p.2) ∧
    app (liftA (P.UpsT μ)) (A.psi' t) = WithLp.toLp 2 (fun p : I × Reg n q W =>
      if P.typ p.1 = μ then
        ((Real.sqrt (P.prob p.1 / P.typeProb μ) : ℝ) : ℂ) * A.st' (P.str p.1) t p.2 else 0) := by
  have hpsi := psi_apply A t
  have hpsi' := psi'_apply A t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨j, a⟩
    rw [liftUps_apply P _ _ hpsi]
    exact (runY_apply P A (fun j => ((Real.sqrt (P.prob j) : ℝ) : ℂ)) t j a).symm
  · ext ⟨j, a⟩
    rw [liftUpsT_apply P μ _ _ hpsi, initYT_eq]
    exact (runY_apply P A (fun j => if P.typ j = μ then
      ((Real.sqrt (P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0) t j a).symm
  · ext ⟨j, a⟩
    rw [liftUps_apply P _ _ hpsi']
    exact (runY'_apply P A (fun j => ((Real.sqrt (P.prob j) : ℝ) : ℂ)) t j a).symm
  · ext ⟨j, a⟩
    rw [liftUpsT_apply P μ _ _ hpsi', initYT_eq]
    exact (runY'_apply P A (fun j => if P.typ j = μ then
      ((Real.sqrt (P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0) t j a).symm
  · ext ⟨j, a⟩
    rw [liftUps_apply P _ _ hpsi]
  · ext ⟨j, a⟩
    rw [liftUpsT_apply P μ _ _ hpsi]
    simp only [PiLp.toLp_apply]
    split_ifs <;> simp
  · ext ⟨j, a⟩
    rw [liftUps_apply P _ _ hpsi']
  · ext ⟨j, a⟩
    rw [liftUpsT_apply P μ _ _ hpsi']
    simp only [PiLp.toLp_apply]
    split_ifs <;> simp
