-- Prove2me | solution 1 for KDistinctLB.theorem_3_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:49:45.925103+00:00
-- url     : https://prove2.me/submissions/96340f5a-bcad-40cb-ac39-a08f034e5dfa

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_1e.hex_08.Def_KDistinctLB_DualPoly
import Theorems.hex_e4.hex_7b.Thm_KDistinctLB_corollary_3_14

open Classical

open KDistinctLB

open scoped Kronecker

namespace KD315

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


/-- A dual polynomial of any degree is orthogonal to the constants: `Σ_x θ(x) = 0`. -/
lemma sum_theta_zero {d : ℕ} {θ : Inp n 2 → ℝ} (hθ : IsDualPoly d θ) : ∑ x, θ x = 0 := by
  have h0 : KDistinctLB.fourier (0 : Inp n 2) ∈ Xle n 2 d := by
    apply Submodule.subset_span
    exact ⟨0, by simp [supp], rfl⟩
  have h := hθ.2 _ h0
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp [realVec, KDistinctLB.fourier, dotProduct, zeta, SelectiveDPT.rootPow] at h
  rw [← Finset.mul_sum] at h
  have hne : ((Real.sqrt ((2:ℝ) ^ n) : ℂ))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 := (mul_eq_zero.mp h).resolve_left hne
  exact_mod_cast h2

/-- Each outcome probability is at most `1`. -/
lemma meas_le_one (A : QueryAlg n 2 W (ZMod 2)) (y : Inp n 2) (T : ℕ) (ρ : ZMod 2) :
    ‖app (A.meas ρ) (A.st' y T)‖ ^ 2 ≤ 1 := by
  have hsum := sum_norm_meas A.meas A.meas_orth (A.st' y T)
  rw [norm_st', one_pow] at hsum
  rw [← hsum]
  exact Finset.single_le_sum (f := fun ρ => ‖app (A.meas ρ) (A.st' y T)‖ ^ 2)
    (fun ρ _ => sq_nonneg _) (Finset.mem_univ ρ)

end KD315

/-- **Theorem 3.15** (arXiv:2604.05133v2, p. 19). Let `θ` be a dual polynomial of degree `2T`,
`p_y = |θ(y)|`, `f : {0,1}^n → {0,1}` total and `ε = Σ_x θ(x) f(x)` (Eq. (3.34)). Any quantum
algorithm evaluating `f` and making `T` queries has success probability at most `1 − ε`. -/
theorem solution {n : ℕ} (T : ℕ) (θ : Inp n 2 → ℝ) (hθ : IsDualPoly (2 * T) θ)
    (f : Inp n 2 → ZMod 2) {W : Type*} [Fintype W] [DecidableEq W]
    (A : QueryAlg n 2 W (ZMod 2)) :
    (boolProblem θ f).successProb A T ≤ 1 - ∑ x, θ x * ((f x).val : ℝ) := by
  have hg := corollary_3_14 T θ hθ A
  rw [KD315.succ_eq] at hg ⊢
  have h0 := KD315.sum_theta_zero hθ
  have h1 := hθ.1
  -- per-input bound
  have key : ∀ y, |θ y| * ‖app (A.meas (f y)) (A.st' y T)‖ ^ 2 ≤
      |θ y| * ‖app (A.meas (gOf θ y)) (A.st' y T)‖ ^ 2 +
        ((θ y + |θ y|) / 2 - θ y * ((f y).val : ℝ)) := by
    intro y
    have hle0 := KD315.meas_le_one A y T 0
    have hle1 := KD315.meas_le_one A y T 1
    have hnn0 := sq_nonneg ‖app (A.meas 0) (A.st' y T)‖
    have hnn1 := sq_nonneg ‖app (A.meas 1) (A.st' y T)‖
    rcases le_or_gt 0 (θ y) with hpos | hneg
    · have hgy : gOf θ y = 1 := by simp [gOf, hpos]
      rw [abs_of_nonneg hpos, hgy]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f y) with hfy | hfy
      · rw [hfy]
        simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero]
        have := mul_le_mul_of_nonneg_left hle0 hpos
        have := mul_nonneg hpos hnn1
        linarith
      · rw [hfy]
        simp only [ZMod.val_one, Nat.cast_one, mul_one]
        linarith
    · have hgy : gOf θ y = 0 := by simp [gOf, not_le.mpr hneg]
      rw [abs_of_neg hneg, hgy]
      have hn : 0 ≤ -θ y := neg_nonneg.mpr hneg.le
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f y) with hfy | hfy
      · rw [hfy]
        simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero]
        linarith
      · rw [hfy]
        simp only [ZMod.val_one, Nat.cast_one, mul_one]
        have := mul_le_mul_of_nonneg_left hle1 hn
        have := mul_nonneg hn hnn0
        linarith
  calc ∑ y, |θ y| * ‖app (A.meas (f y)) (A.st' y T)‖ ^ 2
      ≤ ∑ y, (|θ y| * ‖app (A.meas (gOf θ y)) (A.st' y T)‖ ^ 2 +
          ((θ y + |θ y|) / 2 - θ y * ((f y).val : ℝ))) := Finset.sum_le_sum (fun y _ => key y)
    _ = 1 - ∑ x, θ x * ((f x).val : ℝ) := by
      rw [Finset.sum_add_distrib, hg, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_add_distrib, h0, h1]
      ring
