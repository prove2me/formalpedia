-- Prove2me | solution 1 for KDistinctLB.lemma_6_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:13:58.269485+00:00
-- url     : https://prove2.me/submissions/0906bbb5-7789-41ca-a3e2-8afb004dda5a

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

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


namespace KD36

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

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

lemma sum_st_sq (A : QueryAlg n q W R) (x : Inp n q) (t : ℕ) :
    ∑ a, ‖A.st x t a‖ ^ 2 = 1 := by
  rw [← norm_sq_eq, norm_st, one_pow]

lemma sum_st'_sq (A : QueryAlg n q W R) (x : Inp n q) (t : ℕ) :
    ∑ a, ‖A.st' x t a‖ ^ 2 = 1 := by
  rw [← norm_sq_eq, norm_st', one_pow]

/-- A vector with coordinates `c_j f_j(a)`, `‖f_j‖ = 1`, has squared norm `Σ_j |c_j|²`. -/
lemma norm_weighted (v : EuclideanSpace ℂ (I × Reg n q W)) (c : I → ℂ)
    (f : I → EuclideanSpace ℂ (Reg n q W)) (hf : ∀ j, ∑ a, ‖f j a‖ ^ 2 = 1)
    (hv : ∀ j a, v (j, a) = c j * f j a) : ‖v‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  rw [norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [hv, norm_mul, mul_pow]
  rw [← Finset.mul_sum, hf, mul_one]

lemma norm_sqrt_sq (p : ℝ) (hp : 0 ≤ p) : ‖((Real.sqrt p : ℝ) : ℂ)‖ ^ 2 = p := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]

lemma sum_weights (P : HiddenProblem n q M I R) (hP : P.IsDistribution) :
    ∑ j, ‖((Real.sqrt (P.prob j) : ℝ) : ℂ)‖ ^ 2 = 1 := by
  rw [← hP.2]
  exact Finset.sum_congr rfl (fun j _ => norm_sqrt_sq _ (hP.1 j))

lemma sum_weightsT (P : HiddenProblem n q M I R) (hP : P.IsDistribution) (hpos : P.TypesPos)
    (μ : M) :
    ∑ j, ‖(if P.typ j = μ then ((Real.sqrt (P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0)‖ ^ 2
      = 1 := by
  have hμ := hpos μ
  have h : ∀ j, ‖(if P.typ j = μ then ((Real.sqrt (P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0)‖ ^ 2
      = (if P.typ j = μ then P.prob j else 0) / P.typeProb μ := by
    intro j
    split_ifs
    · exact norm_sqrt_sq _ (div_nonneg (hP.1 j) hμ.le)
    · simp
  simp only [h]
  rw [← Finset.sum_div]
  exact div_self hμ.ne'

end KD36


namespace KD36

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma zeta_eq_std (a : ZMod q) : zeta q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma zeta_add (a b : ZMod q) : zeta q (a + b) = zeta q a * zeta q b := by
  simp only [zeta_eq_std, AddChar.map_add_eq_mul]

lemma zeta_zero : zeta q 0 = 1 := by
  rw [zeta_eq_std, AddChar.map_zero_eq_one]

/-- Orthogonality of characters: `Σ_x ω^{σ·x} = 0` for `σ ≠ 0`. -/
lemma char_sum (σ : Inp n q) (hσ : σ ≠ 0) :
    ∑ x : Inp n q, zeta q (∑ i, σ i * x i) = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i0, σ i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hσ (funext h)
  set e : Inp n q := Pi.single i0 1 with he
  have hge : zeta q (∑ i, σ i * e i) ≠ 1 := by
    have : ∑ i, σ i * e i = σ i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [he]
      · intro b _ hb
        simp [he, Pi.single_apply, hb]
      · simp
    rw [this, zeta_eq_std]
    intro h1
    apply hi0
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h1
    exact ZMod.injective_stdAddChar h1
  have hshift : ∑ x : Inp n q, zeta q (∑ i, σ i * x i) =
      zeta q (∑ i, σ i * e i) * ∑ x : Inp n q, zeta q (∑ i, σ i * x i) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun x => ?_)).symm
    simp only [Equiv.coe_addLeft, Pi.add_apply, mul_add, Finset.sum_add_distrib, zeta_add]
  have h1 : (1 - zeta q (∑ i, σ i * e i)) * ∑ x : Inp n q, zeta q (∑ i, σ i * x i) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hge
  · exact h

/-- The columns of a Fourier projector excluding `σ = 0` sum to zero. -/
lemma fourierProj_rowsum (𝓛 : Set (Finset (Fin n))) (h𝓛 : ∅ ∉ 𝓛) (x' : Inp n q) :
    ∑ x, fourierProj (q := q) 𝓛 x' x = 0 := by
  unfold fourierProj
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  by_cases hs : supp σ ∈ 𝓛
  · have hσ : σ ≠ 0 := by
      rintro rfl
      apply h𝓛
      have : supp (0 : Inp n q) = ∅ := by
        ext i
        simp [supp]
      rw [← this]
      exact hs
    simp only [hs, if_true]
    rw [← Finset.mul_sum]
    have : ∑ x, star (KDistinctLB.fourier σ x) = 0 := by
      simp only [KDistinctLB.fourier, PiLp.toLp_apply, star_mul', ← Finset.mul_sum]
      have hc : ∑ x : Inp n q, star (zeta q (∑ i, σ i * x i)) = 0 := by
        rw [← star_sum, char_sum σ hσ, star_zero]
      rw [hc, mul_zero]
    rw [this, mul_zero]
  · simp [hs]

lemma knowOp_rowsum (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n)))
    (hL : IsKnowledgeSystem L) (j : I) : ∑ x, P.knowOp L j x = 0 := by
  have hT : ∀ μ, ∑ x, P.knowOpT L μ j x = 0 := by
    intro μ
    show ∑ x, ∑ x', P.UpsT μ j x' * fourierProj (q := q) (L μ) x' x = 0
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fourierProj_rowsum (L μ) (hL μ).1, mul_zero,
      Finset.sum_const_zero]
  unfold HiddenProblem.knowOp
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hT, mul_zero, Finset.sum_const_zero]

lemma norm_onA_app {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup (Reg n q W) ℂ) (w : EuclideanSpace ℂ (ι × Reg n q W)) :
    ‖app (onA (U : Matrix (Reg n q W) (Reg n q W) ℂ)) w‖ = ‖w‖ := by
  have h : ‖app (onA (U : Matrix (Reg n q W) (Reg n q W) ℂ)) w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hrow : ∀ a, app (onA (U : Matrix (Reg n q W) (Reg n q W) ℂ)) w (j, a) =
        app (U : Matrix (Reg n q W) (Reg n q W) ℂ) (WithLp.toLp 2 fun a' => w (j, a')) a := by
      intro a
      rw [app_onA, app_apply]
    simp only [hrow]
    rw [← norm_sq_eq, norm_app_unitary, norm_sq_eq]
  exact eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _) h

lemma liftA_onA_comm {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (K : Matrix κ ι ℂ) (U : Matrix (Reg n q W) (Reg n q W) ℂ)
    (ψ : EuclideanSpace ℂ (ι × Reg n q W)) :
    app (liftA K) (app (onA U) ψ) = app (onA U) (app (liftA K) ψ) := by
  ext ⟨j, a⟩
  rw [app_liftA, app_onA]
  simp only [app_onA, app_liftA, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun x _ => ?_))
  ring

end KD36

namespace KD321

variable {n q : ℕ} [NeZero q] {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]

lemma zeta_eq_std (a : ZMod q) : zeta q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma zeta_add (a b : ZMod q) : zeta q (a + b) = zeta q a * zeta q b := by
  simp only [zeta_eq_std, AddChar.map_add_eq_mul]

lemma norm_zeta (a : ZMod q) : ‖zeta q a‖ = 1 := by
  unfold zeta SelectiveDPT.rootPow
  have : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma star_zeta (a : ZMod q) : star (zeta q a) = zeta q (-a) := by
  have h1 : zeta q (-a) = (zeta q a)⁻¹ := by
    rw [zeta_eq_std, zeta_eq_std, AddChar.map_neg_eq_inv]
  rw [h1, Complex.inv_eq_conj (norm_zeta a)]
  rfl

lemma dot_single (σ : Inp n q) (i : Fin n) (c : ZMod q) (y : Inp n q) :
    ∑ k, (σ + (Pi.single i c : Inp n q)) k * y k = (∑ k, σ k * y k) + c * y i := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

lemma dot_single_sub (σ : Inp n q) (i : Fin n) (c : ZMod q) (y : Inp n q) :
    ∑ k, (σ - (Pi.single i c : Inp n q)) k * y k = (∑ k, σ k * y k) - c * y i := by
  have := dot_single (σ - (Pi.single i c : Inp n q)) i c y
  simp only [sub_add_cancel] at this
  rw [this]
  ring

lemma fourier_apply (σ : Inp n q) (y : Inp n q) :
    KDistinctLB.fourier σ y = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * zeta q (∑ k, σ k * y k) := rfl

lemma zeta_mul_fourier (σ : Inp n q) (i : Fin n) (c : ZMod q) (y : Inp n q) :
    zeta q (c * y i) * KDistinctLB.fourier σ y = KDistinctLB.fourier (σ + Pi.single i c) y := by
  rw [fourier_apply, fourier_apply, dot_single, zeta_add]
  ring

lemma star_fourier_mul_zeta (σ : Inp n q) (i : Fin n) (c : ZMod q) (x : Inp n q) :
    star (KDistinctLB.fourier σ x) * zeta q (c * x i) =
      star (KDistinctLB.fourier (σ - Pi.single i c) x) := by
  rw [fourier_apply, fourier_apply, dot_single_sub, star_mul', star_mul', star_zeta, star_zeta]
  have hs : star (((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ)) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hs, mul_assoc, ← zeta_add]
  congr 2
  ring

/-- A Fourier projector onto a family of supports invariant under changing coordinate `i`
commutes with the phase `O_{i,c}`. -/
lemma proj_comm (𝓛 : Set (Finset (Fin n))) (i : Fin n) (c : ZMod q)
    (h𝓛 : ∀ σ : Inp n q, supp (σ + Pi.single i c) ∈ 𝓛 ↔ supp σ ∈ 𝓛) (y x : Inp n q) :
    fourierProj (q := q) 𝓛 y x * zeta q (c * x i) =
      zeta q (c * y i) * fourierProj (q := q) 𝓛 y x := by
  unfold fourierProj
  rw [Finset.sum_mul, Finset.mul_sum]
  have hL : ∀ σ : Inp n q, (if supp σ ∈ 𝓛 then KDistinctLB.fourier σ y *
      star (KDistinctLB.fourier σ x) else 0) * zeta q (c * x i) =
      if supp σ ∈ 𝓛 then KDistinctLB.fourier σ y *
        star (KDistinctLB.fourier (σ - Pi.single i c) x) else 0 := by
    intro σ
    split_ifs
    · rw [mul_assoc, star_fourier_mul_zeta]
    · simp
  have hR : ∀ σ : Inp n q, zeta q (c * y i) * (if supp σ ∈ 𝓛 then KDistinctLB.fourier σ y *
      star (KDistinctLB.fourier σ x) else 0) =
      if supp σ ∈ 𝓛 then KDistinctLB.fourier (σ + Pi.single i c) y *
        star (KDistinctLB.fourier σ x) else 0 := by
    intro σ
    split_ifs
    · rw [← mul_assoc, zeta_mul_fourier]
    · simp
  simp only [hL, hR]
  refine (Fintype.sum_equiv (Equiv.addRight (Pi.single i c : Inp n q)) _ _ (fun τ => ?_)).symm
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  by_cases h : supp τ ∈ 𝓛
  · rw [if_pos h, if_pos ((h𝓛 τ).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((h𝓛 τ).mp h'))]

lemma supp_single_insert (σ : Inp n q) (i : Fin n) (c : ZMod q) :
    insert i (supp (σ + Pi.single i c)) = insert i (supp σ) := by
  ext k
  simp only [Finset.mem_insert, supp, Finset.mem_filter, Finset.mem_univ, true_and,
    Pi.add_apply]
  by_cases hk : k = i
  · simp [hk]
  · simp [hk, Pi.single_apply]

lemma fourierProj_add (L : M → Set (Finset (Fin n)))
    (hL : ∀ μ, ∀ S S' : Finset (Fin n), S ⊆ S' → S ∈ L μ → S' ∈ L μ) (μ : M)
    (i : Fin n) (y x : Inp n q) :
    fourierProj (q := q) (L μ) y x + fourierProj (q := q) (Ldel L i μ) y x =
      fourierProj (q := q) {S | insert i S ∈ L μ} y x := by
  unfold fourierProj
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  by_cases h1 : supp σ ∈ L μ
  · have h2 : supp σ ∉ Ldel L i μ := fun h => h.1 h1
    have h3 : supp σ ∈ {S : Finset (Fin n) | insert i S ∈ L μ} :=
      hL μ _ _ (Finset.subset_insert i _) h1
    rw [if_pos h1, if_neg h2, if_pos h3, add_zero]
  · have h2 : supp σ ∈ Ldel L i μ ↔ supp σ ∈ {S : Finset (Fin n) | insert i S ∈ L μ} := by
      simp only [Ldel, Set.mem_setOf_eq]
      exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
    rw [if_neg h1, zero_add]
    by_cases h3 : supp σ ∈ {S : Finset (Fin n) | insert i S ∈ L μ}
    · rw [if_pos (h2.mpr h3), if_pos h3]
    · rw [if_neg (fun h => h3 (h2.mp h)), if_neg h3]

lemma knowOpT_apply (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) (μ : M)
    (j : I) (x : Inp n q) :
    P.knowOpT L μ j x = (if P.typ j = μ then
      ((Real.sqrt ((q : ℝ) ^ n * P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0) *
        fourierProj (q := q) (L μ) (P.str j) x := by
  show ∑ x', P.UpsT μ j x' * fourierProj (q := q) (L μ) x' x = _
  rw [Finset.sum_eq_single (P.str j)]
  · by_cases h : P.typ j = μ
    · simp [HiddenProblem.UpsT, h]
    · simp [HiddenProblem.UpsT, h]
  · intro b _ hb
    simp [HiddenProblem.UpsT, Ne.symm hb]
  · simp

end KD321

namespace KD322

open KD321

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma app_apply' {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma app_diag' {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (v : EuclideanSpace ℂ ι)
    (p : ι) : app (Matrix.diagonal d) v p = d p * v p := by
  rw [app_apply']
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

lemma app_liftA' {ι κ α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (K : Matrix κ ι ℂ)
    (v : EuclideanSpace ℂ (ι × α)) (j : κ) (a : α) :
    app (liftA K) v (j, a) = ∑ x, K j x * v (x, a) := by
  rw [app_apply', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [liftA, Matrix.kroneckerMap_apply]
  · intro b _ hb
    simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hb)]
  · simp

lemma app_psiDel (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n)))
    (v : EuclideanSpace ℂ (Inp n q × Reg n q W)) (j : I) (a : Reg n q W) :
    app (P.psiDel (W := W) L) v (j, a) = ∑ x, P.knowOp (Ldel L a.1.1) j x * v (x, a) := by
  rw [app_apply', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [HiddenProblem.psiDel]
  · intro b _ hb
    simp [HiddenProblem.psiDel, Ne.symm hb]
  · simp

/-- The entrywise form of Lemma 3.21. -/
lemma entry_id (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n)))
    (hL : ∀ μ, ∀ S S' : Finset (Fin n), S ⊆ S' → S ∈ L μ → S' ∈ L μ) (μ : M) (i : Fin n)
    (c : ZMod q) (j : I) (x : Inp n q) :
    P.knowOpT L μ j x * zeta q (c * x i) - zeta q (c * P.str j i) * P.knowOpT L μ j x =
      zeta q (c * P.str j i) * P.knowOpT (Ldel L i) μ j x -
        P.knowOpT (Ldel L i) μ j x * zeta q (c * x i) := by
  rw [knowOpT_apply, knowOpT_apply]
  have hinv : ∀ σ : Inp n q, supp (σ + Pi.single i c) ∈ {S : Finset (Fin n) | insert i S ∈ L μ} ↔
      supp σ ∈ {S : Finset (Fin n) | insert i S ∈ L μ} := by
    intro σ
    simp only [Set.mem_setOf_eq, supp_single_insert]
  have hc := proj_comm {S : Finset (Fin n) | insert i S ∈ L μ} i c hinv (P.str j) x
  rw [← fourierProj_add L hL μ i] at hc
  linear_combination ((if P.typ j = μ then
      ((Real.sqrt ((q : ℝ) ^ n * P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0)) * hc

lemma knowOp_apply (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) (j : I)
    (x : Inp n q) :
    P.knowOp L j x = ∑ μ, ((Real.sqrt (P.typeProb μ) : ℝ) : ℂ) * P.knowOpT L μ j x := by
  unfold HiddenProblem.knowOp
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

lemma entry_id' (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n)))
    (hL : ∀ μ, ∀ S S' : Finset (Fin n), S ⊆ S' → S ∈ L μ → S' ∈ L μ) (i : Fin n)
    (c : ZMod q) (j : I) (x : Inp n q) :
    P.knowOp L j x * zeta q (c * x i) - zeta q (c * P.str j i) * P.knowOp L j x =
      zeta q (c * P.str j i) * P.knowOp (Ldel L i) j x -
        P.knowOp (Ldel L i) j x * zeta q (c * x i) := by
  rw [knowOp_apply, knowOp_apply]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  have := entry_id P L hL μ i c j x
  linear_combination ((Real.sqrt (P.typeProb μ) : ℝ) : ℂ) * this

end KD322


namespace KD613

variable {n q : ℕ} [NeZero q]

lemma inner_eq_sum {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℂ ι) :
    inner ℂ x y = ∑ p, star (x p) * y p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp [mul_comm]

lemma app_diagI {ι : Type*} [Fintype ι] {inst : DecidableEq ι} (d : ι → ℂ)
    (v : EuclideanSpace ℂ ι) (p : ι) : app (@Matrix.diagonal ι ℂ inst _ d) v p = d p * v p := by
  rw [KD36.app_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

lemma inner_diag_real {ι : Type*} [Fintype ι] {inst : DecidableEq ι} (d : ι → ℂ)
    (hd : ∀ p, star (d p) = d p) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (app (@Matrix.diagonal ι ℂ inst _ d) x) y =
      inner ℂ x (app (@Matrix.diagonal ι ℂ inst _ d) y) := by
  rw [inner_eq_sum, inner_eq_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [app_diagI, app_diagI, star_mul', hd]
  ring

lemma norm_diag_unit {ι : Type*} [Fintype ι] {inst : DecidableEq ι} (d : ι → ℂ)
    (hd : ∀ p, ‖d p‖ = 1) (v : EuclideanSpace ℂ ι) :
    ‖app (@Matrix.diagonal ι ℂ inst _ d) v‖ = ‖v‖ := by
  have h : ‖app (@Matrix.diagonal ι ℂ inst _ d) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [KD36.norm_sq_eq, KD36.norm_sq_eq]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [app_diagI, norm_mul, hd, one_mul]
  exact KD36.eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _) h

end KD613

open KD613 in
theorem solution {n q : ℕ} [NeZero q] (Mc : Finset (HPart n))
    (hMc : ∀ μ ∈ Mc, IsHighlighted μ) (pM : Mc → ℝ) (hpos : ∀ μ, 0 < pM μ)
    {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R] (A : QueryAlg n q W R) (t : ℕ) :
    ‖app (liftA ((hlProblem (q := q) Mc pM).knowOp (hlKS Mc))) (A.psi (t + 1))‖ ^ 2 -
        ‖app (liftA ((hlProblem (q := q) Mc pM).knowOp (hlKS Mc))) (A.psi t)‖ ^ 2 ≤
      2 * ‖app (Xi (q := q) Mc W)
            (app (liftA ((hlProblem (q := q) Mc pM).knowOp (hlKS Mc))) (A.psi' t))‖ *
          (‖app ((hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc)) (A.psi' t)‖ +
            ‖app ((hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc)) (A.psi (t + 1))‖) +
        (‖app ((hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc)) (A.psi' t)‖ +
            ‖app ((hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc)) (A.psi (t + 1))‖) ^ 2 := by
  set P := hlProblem (q := q) Mc pM with hPdef
  have hup : ∀ μ, ∀ S S' : Finset (Fin n), S ⊆ S' → S ∈ hlKS Mc μ → S' ∈ hlKS Mc μ := by
    intro μ S S' hSS' hS
    simp only [hlKS, hlL, Set.mem_setOf_eq] at hS ⊢
    exact hS.trans hSS'
  -- the identity of Corollary 3.22
  have h322 : app (liftA (P.knowOp (hlKS Mc))) (A.psi (t + 1)) -
      app (P.combOracleY (W := W)) (app (liftA (P.knowOp (hlKS Mc))) (A.psi' t)) =
      app (P.combOracleY (W := W)) (app (P.psiDel (W := W) (hlKS Mc)) (A.psi' t)) -
        app (P.psiDel (W := W) (hlKS Mc)) (A.psi (t + 1)) := by
    have hpsi : A.psi (t + 1) = app (combOracleX (n := n) (q := q) (W := W)) (A.psi' t) := rfl
    ext ⟨j, a⟩
    simp only [PiLp.sub_apply]
    rw [hpsi, HiddenProblem.combOracleY, app_diagI, app_diagI, KD322.app_liftA',
      KD322.app_liftA', KD322.app_psiDel, KD322.app_psiDel]
    simp only [combOracleX, app_diagI]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have := KD322.entry_id' P (hlKS Mc) hup a.1.1 a.1.2 j x
    linear_combination (A.psi' t (x, a)) * this
  -- the vectors
  set Y := app (P.combOracleY (W := W)) (app (liftA (P.knowOp (hlKS Mc))) (A.psi' t)) with hY
  set D := app (liftA (P.knowOp (hlKS Mc))) (A.psi (t + 1)) - Y with hDdef
  set a := ‖app (P.psiDel (W := W) (hlKS Mc)) (A.psi' t)‖ with ha
  set b := ‖app (P.psiDel (W := W) (hlKS Mc)) (A.psi (t + 1))‖ with hb
  set c := ‖app (Xi (q := q) Mc W) (app (liftA (P.knowOp (hlKS Mc))) (A.psi' t))‖ with hc
  have hOn : ∀ v, ‖app (P.combOracleY (W := W)) v‖ = ‖v‖ := by
    intro v
    rw [HiddenProblem.combOracleY]
    exact norm_diag_unit _ (fun p => KD36.norm_zeta _) v
  -- `‖Y‖ = ‖Υ⁺ψ_t‖` (Proposition 3.19(b))
  have hYn : ‖Y‖ = ‖app (liftA (P.knowOp (hlKS Mc))) (A.psi t)‖ := by
    rw [hY, hOn]
    show ‖app (liftA (P.knowOp (hlKS Mc))) (app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ))
      (A.psi t))‖ = _
    rw [KD36.liftA_onA_comm, KD36.norm_onA_app]
  have hDn : ‖D‖ ≤ a + b := by
    rw [h322]
    calc ‖app (P.combOracleY (W := W)) (app (P.psiDel (W := W) (hlKS Mc)) (A.psi' t)) -
          app (P.psiDel (W := W) (hlKS Mc)) (A.psi (t + 1))‖
        ≤ ‖app (P.combOracleY (W := W)) (app (P.psiDel (W := W) (hlKS Mc)) (A.psi' t))‖ +
          ‖app (P.psiDel (W := W) (hlKS Mc)) (A.psi (t + 1))‖ := norm_sub_le _ _
      _ = a + b := by rw [hOn]
  -- `Ψ^∂` vanishes outside the range of `Ξ`
  have hzero : ∀ (v : EuclideanSpace ℂ (Inp n q × Reg n q W)) (p : _ × Reg n q W),
      p.2.1.1 ∉ p.1.1.1.2 → app (P.psiDel (W := W) (hlKS Mc)) v p = 0 := by
    intro v p hp
    obtain ⟨j, a'⟩ := p
    rw [KD322.app_psiDel]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    have hK : P.knowOp (Ldel (hlKS Mc) a'.1.1) j x = 0 := by
      rw [KD322.knowOp_apply]
      refine Finset.sum_eq_zero (fun μ _ => ?_)
      rw [KD321.knowOpT_apply]
      by_cases hμ : P.typ j = μ
      · have hempty : ∀ S : Finset (Fin n), S ∉ Ldel (hlKS Mc) a'.1.1 μ := by
          intro S hS
          simp only [Ldel, hlKS, hlL, Set.mem_setOf_eq] at hS
          obtain ⟨hS1, hS2⟩ := hS
          apply hS1
          intro y hy
          have := hS2 hy
          rw [Finset.mem_insert] at this
          rcases this with hyi | hyS
          · subst hyi
            have hj : P.typ j = j.1 := rfl
            rw [← hμ, hj] at hy
            exact absurd hy hp
          · exact hyS
        have hproj : fourierProj (q := q) (Ldel (hlKS Mc) a'.1.1 μ) (P.str j) x = 0 := by
          unfold fourierProj
          refine Finset.sum_eq_zero (fun σ _ => ?_)
          rw [if_neg (hempty _)]
        rw [hproj, mul_zero, mul_zero]
      · simp [hμ]
    rw [hK, zero_mul]
  have hXiD : app (Xi (q := q) Mc W) D = D := by
    rw [h322]
    ext p
    rw [Xi, app_diagI]
    by_cases hp : p.2.1.1 ∈ p.1.1.1.2
    · simp [hp]
    · simp only [hp, if_false, zero_mul]
      simp only [PiLp.sub_apply]
      rw [HiddenProblem.combOracleY, app_diagI, hzero _ p hp, hzero _ p hp]
      ring
  have hXiY : app (Xi (q := q) Mc W) Y = app (P.combOracleY (W := W))
      (app (Xi (q := q) Mc W) (app (liftA (P.knowOp (hlKS Mc))) (A.psi' t))) := by
    ext p
    rw [hY, Xi, HiddenProblem.combOracleY, app_diagI, app_diagI, app_diagI, app_diagI]
    ring
  have hinner : inner ℂ Y D = inner ℂ (app (Xi (q := q) Mc W) Y) D := by
    conv_lhs => rw [← hXiD]
    rw [Xi, inner_diag_real]
    intro p
    split_ifs <;> simp
  have hre : RCLike.re (inner ℂ Y D) ≤ c * (a + b) := by
    calc RCLike.re (inner ℂ Y D) ≤ ‖inner ℂ Y D‖ := RCLike.re_le_norm _
      _ = ‖inner ℂ (app (Xi (q := q) Mc W) Y) D‖ := by rw [hinner]
      _ ≤ ‖app (Xi (q := q) Mc W) Y‖ * ‖D‖ := norm_inner_le_norm _ _
      _ = c * ‖D‖ := by rw [hXiY, hOn]
      _ ≤ c * (a + b) := mul_le_mul_of_nonneg_left hDn (norm_nonneg _)
  have hX : app (liftA (P.knowOp (hlKS Mc))) (A.psi (t + 1)) = Y + D := by
    rw [hDdef]
    abel
  rw [hX, @norm_add_sq ℂ, hYn]
  have hD2 : ‖D‖ ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hDn 2
  nlinarith
