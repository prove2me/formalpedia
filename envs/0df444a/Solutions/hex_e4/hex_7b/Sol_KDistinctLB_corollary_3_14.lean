-- Prove2me | solution 1 for KDistinctLB.corollary_3_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:46:09.735593+00:00
-- url     : https://prove2.me/submissions/bc32e964-a98e-4d51-83a3-cd90241cae81

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_1e.hex_08.Def_KDistinctLB_DualPoly
import Theorems.hex_61.hex_b7.Thm_KDistinctLB_proposition_3_2
import Theorems.hex_9c.hex_05.Thm_KDistinctLB_lemma_3_12
import Theorems.hex_3e.hex_2a.Thm_KDistinctLB_claim_3_13

open Classical

open KDistinctLB

open scoped Kronecker

namespace KD314

variable {n q : ℕ} [NeZero q] {R W : Type*} [Fintype R] [Fintype W] [DecidableEq W]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma app_liftA {ι κ α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (K : Matrix κ ι ℂ)
    (v : EuclideanSpace ℂ (ι × α)) (j : κ) (a : α) :
    app (liftA K) v (j, a) = ∑ x, K j x * v (x, a) := by
  rw [app_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply]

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

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

lemma eq_of_sq_eq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have := (sq_eq_sq_iff_abs_eq_abs a b).mp h
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at this

lemma norm_app_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (v : EuclideanSpace ℂ α) :
    ‖app (U : Matrix α α ℂ) v‖ = ‖v‖ := by
  have h1 : ‖app (U : Matrix α α ℂ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    congr 1
    simp only [app, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    have hU : Matrix.conjTranspose (U : Matrix α α ℂ) * (U : Matrix α α ℂ) = 1 := by
      have := Matrix.UnitaryGroup.star_mul_self U
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    exact dotProduct_comm _ _
  exact eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _) h1

lemma norm_zeta (a : ZMod q) : ‖zeta q a‖ = 1 := by
  unfold zeta SelectiveDPT.rootPow
  have : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_app_oracle (x : Inp n q) (v : EuclideanSpace ℂ (Reg n q W)) :
    ‖app (oracle x : Matrix (Reg n q W) (Reg n q W) ℂ) v‖ = ‖v‖ := by
  have h : ‖app (oracle x : Matrix (Reg n q W) (Reg n q W) ℂ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, oracle_eq]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [app_diag, norm_mul, norm_zeta, one_mul]
  exact eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _) h

lemma norm_st (A : QueryAlg n q W R) (x : Inp n q) : ∀ t, ‖A.st x t‖ = 1 := by
  intro t
  induction t with
  | zero => exact A.init_norm
  | succ t ih =>
    show ‖app (oracle x) (app (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ) (A.st x t))‖ = 1
    rw [norm_app_oracle, norm_app_unitary, ih]

lemma norm_st' (A : QueryAlg n q W R) (x : Inp n q) (t : ℕ) : ‖A.st' x t‖ = 1 := by
  rw [QueryAlg.st', norm_app_unitary, norm_st]

/-- For an orthogonal measurement `{Π_ρ}`, `Σ_ρ ‖Π_ρ v‖² = ‖v‖²`. -/
lemma sum_norm_meas {α : Type*} [Fintype α] [DecidableEq α] (Pm : R → Matrix α α ℂ)
    (hPm : IsOrthMeas Pm) (v : EuclideanSpace ℂ α) :
    ∑ ρ, ‖app (Pm ρ) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have key : ∀ ρ, ‖app (Pm ρ) v‖ ^ 2 = (dotProduct (Matrix.mulVec (Pm ρ) (WithLp.ofLp v)) (star (WithLp.ofLp v))).re := by
    intro ρ
    have hinner : inner ℂ (app (Pm ρ) v) (app (Pm ρ) v) = inner ℂ v (app (Pm ρ) v) := by
      simp only [app, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
      rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        (hPm.1 ρ).eq, hPm.2.1 ρ, dotProduct_comm]
    rw [@norm_sq_eq_re_inner ℂ, hinner]
    simp only [app, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    rfl
  rw [Finset.sum_congr rfl (fun ρ _ => key ρ), ← Complex.re_sum]
  have hs : ∑ ρ, dotProduct (Matrix.mulVec (Pm ρ) (WithLp.ofLp v)) (star (WithLp.ofLp v)) =
      dotProduct (Matrix.mulVec (∑ ρ, Pm ρ) (WithLp.ofLp v)) (star (WithLp.ofLp v)) := by
    rw [Matrix.sum_mulVec]
    simp only [dotProduct_comm _ (star (WithLp.ofLp v))]
    rw [dotProduct_sum]
  rw [hs, hPm.2.2.2, Matrix.one_mulVec, @norm_sq_eq_re_inner ℂ]
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  rfl

/-- The negative of a dual polynomial is a dual polynomial. -/
lemma neg_dualPoly {d : ℕ} {θ : Inp n 2 → ℝ} (hθ : IsDualPoly d θ) : IsDualPoly d (-θ) := by
  refine ⟨?_, ?_⟩
  · simpa [Pi.neg_apply, abs_neg] using hθ.1
  · intro φ hφ
    have h := hθ.2 φ hφ
    have : realVec (-θ) = -realVec θ := by
      ext x
      simp [realVec]
    rw [this, inner_neg_left, h, neg_zero]

/-- The success probability of evaluating `h` under `p_y = |θ(y)|`. -/
lemma succ_eq (θ : Inp n 2 → ℝ) (h : Inp n 2 → ZMod 2) (A : QueryAlg n 2 W (ZMod 2)) (T : ℕ) :
    (boolProblem θ h).successProb A T =
      ∑ y, |θ y| * ‖app (A.meas (h y)) (A.st' y T)‖ ^ 2 := by
  unfold HiddenProblem.successProb
  refine Finset.sum_congr rfl (fun y _ => ?_)
  simp only [boolProblem, id]
  congr 1
  rw [Finset.sum_eq_single (h y)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- Upper bound `1/2` (Lemma 3.12 with `u = 0` and Claim 3.13). -/
lemma succ_le_half (T : ℕ) (θ : Inp n 2 → ℝ) (hθ : IsDualPoly (2 * T) θ)
    (A : QueryAlg n 2 W (ZMod 2)) :
    (boolProblem θ (gOf θ)).successProb A T ≤ 1 / 2 := by
  have hdist : (boolProblem θ (gOf θ)).IsDistribution := ⟨fun j => abs_nonneg (θ j), hθ.1⟩
  have hv : (boolProblem θ (gOf θ)).IsStronglyAC (1 / Real.sqrt 2)
      (app (liftA (boolProblem θ (gOf θ)).Ups) (A.psi' T)) := by
    refine ⟨Submodule.map (Matrix.toEuclideanLin (boolProblem θ (gOf θ)).Ups) (Xle n 2 T),
      claim_3_13 T θ hθ, ?_⟩
    intro a
    refine ⟨WithLp.toLp 2 (fun x => A.psi' T (x, a)), (proposition_3_2 A T).2 a, ?_⟩
    ext j
    rw [app_liftA]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have h := lemma_3_12 (boolProblem θ (gOf θ)) hdist A T (1 / Real.sqrt 2) 0 (by positivity) 0
    (app (liftA (boolProblem θ (gOf θ)).Ups) (A.psi' T)) (by rw [zero_add]) (by simp) hv
  have h2 : (1 / Real.sqrt 2 + 0) ^ 2 = 1 / 2 := by
    rw [add_zero, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [h, h2]

/-- The success probabilities for `θ` and `-θ` add up to `1`. -/
lemma succ_add_neg (T : ℕ) (θ : Inp n 2 → ℝ) (hθ : ∑ x, |θ x| = 1)
    (A : QueryAlg n 2 W (ZMod 2)) :
    (boolProblem θ (gOf θ)).successProb A T + (boolProblem (-θ) (gOf (-θ))).successProb A T
      = 1 := by
  rw [succ_eq, succ_eq, ← Finset.sum_add_distrib, ← hθ]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hsum := sum_norm_meas A.meas A.meas_orth (A.st' y T)
  rw [norm_st', one_pow] at hsum
  have h01 : ∑ ρ : ZMod 2, ‖app (A.meas ρ) (A.st' y T)‖ ^ 2 =
      ‖app (A.meas 0) (A.st' y T)‖ ^ 2 + ‖app (A.meas 1) (A.st' y T)‖ ^ 2 :=
    Fin.sum_univ_two _
  rw [h01] at hsum
  rw [Pi.neg_apply, abs_neg]
  rcases lt_trichotomy (θ y) 0 with hneg | hzero | hpos
  · have hg : gOf θ y = 0 := by simp [gOf, not_le.mpr hneg]
    have hg' : gOf (-θ) y = 1 := by
      simp only [gOf, Pi.neg_apply]
      rw [if_pos (by linarith)]
    rw [hg, hg', ← mul_add, hsum, mul_one]
  · rw [hzero]
    simp
  · have hg : gOf θ y = 1 := by simp [gOf, le_of_lt hpos]
    have hg' : gOf (-θ) y = 0 := by
      simp only [gOf, Pi.neg_apply]
      rw [if_neg (by linarith)]
    rw [hg, hg', ← mul_add, add_comm, hsum, mul_one]

end KD314

/-- **Corollary 3.14** (arXiv:2604.05133v2, p. 19). With `θ`, `p_y = |θ(y)|` and `g` as in
Section 3.6 (`θ` a dual polynomial of degree `2T`), any quantum algorithm evaluating `g` in `T`
queries has total success probability exactly `1/2`. -/
theorem solution {n : ℕ} (T : ℕ) (θ : Inp n 2 → ℝ) (hθ : IsDualPoly (2 * T) θ)
    {W : Type*} [Fintype W] [DecidableEq W] (A : QueryAlg n 2 W (ZMod 2)) :
    (boolProblem θ (gOf θ)).successProb A T = 1 / 2 := by
  have h1 := KD314.succ_le_half T θ hθ A
  have h2 := KD314.succ_le_half T (-θ) (KD314.neg_dualPoly hθ) A
  have h3 := KD314.succ_add_neg T θ hθ.1 A
  linarith
