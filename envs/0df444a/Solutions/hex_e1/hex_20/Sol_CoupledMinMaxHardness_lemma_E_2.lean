-- Prove2me | solution 1 for CoupledMinMaxHardness.lemma_E_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:45:10.552785+00:00
-- url     : https://prove2.me/submissions/dbed63df-8140-422c-beec-6867ba74e0e3

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_b5.hex_b1.Def_CoupledMinMaxHardness_MatrixNorm
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false
open scoped Matrix

namespace CoupledMinMaxHardness.IND

theorem gradCLM_apply {d : ℕ} (u v : Fin d → ℝ) (q : (Fin d → ℝ) × (Fin d → ℝ)) :
    gradCLM u v q = ∑ i, u i * q.1 i + ∑ i, v i * q.2 i := by
  simp [gradCLM]

theorem bil_hasFDerivAt {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (p : (Fin d → ℝ) × (Fin d → ℝ)) :
    HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => dot q.1 (D *ᵥ q.2 + c))
      (gradCLM (D *ᵥ p.2 + c) (Dᵀ *ᵥ p.1)) p := by
  have hfst : ∀ i : Fin d, HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ _ _)) p := fun i =>
    by
      have h := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℝ) i p.1).comp p
        (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
      exact h
  have hsnd : ∀ i : Fin d, HasFDerivAt (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.2 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ _ _)) p := fun i =>
    by
      have h := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℝ) i p.2).comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
      exact h
  have hrow : ∀ i : Fin d, HasFDerivAt
      (fun q : (Fin d → ℝ) × (Fin d → ℝ) => ∑ j, D i j * q.2 j + c i)
      (∑ j, D i j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ _ _)) p := by
    intro i
    have := HasFDerivAt.sum (u := Finset.univ) (fun j _ => (hsnd j).const_mul (D i j))
    simpa using this.add_const (c i)
  have hterm := fun i => (hfst i).mul (hrow i)
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun i _ => hterm i)
  have hfun : (fun q : (Fin d → ℝ) × (Fin d → ℝ) => dot q.1 (D *ᵥ q.2 + c)) =
      fun q => ∑ i ∈ Finset.univ, q.1 i * (∑ j, D i j * q.2 j + c i) := by
    funext q; simp [dot, Matrix.mulVec, dotProduct]
  have heq : gradCLM (D *ᵥ p.2 + c) (Dᵀ *ᵥ p.1) = ∑ i,
      (p.1 i • ∑ j, D i j • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
        (ContinuousLinearMap.snd ℝ _ _) + (∑ j, D i j * p.2 j + c i) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ _ _)) := by
    refine ContinuousLinearMap.ext fun q => ?_
    rw [gradCLM_apply]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.transpose_apply,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hfun2 : (fun q : (Fin d → ℝ) × (Fin d → ℝ) => ∑ i ∈ Finset.univ, q.1 i * (∑ j, D i j * q.2 j + c i)) =
      ∑ i, (fun q : (Fin d → ℝ) × (Fin d → ℝ) => q.1 i) * fun q => ∑ j, D i j * q.2 j + c i := by
    funext q; simp [Finset.sum_apply]
  rw [hfun, heq, hfun2]
  exact hsum
theorem norm1_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ norm1 M :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem normInf_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ normInf M :=
  Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem col_le_norm1 {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ∑ i, |M i j| ≤ norm1 M :=
  le_ciSup (f := fun j => ∑ i, |M i j|) (Set.finite_range _).bddAbove j

theorem row_le_normInf {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ∑ j, |M i j| ≤ normInf M :=
  le_ciSup (f := fun i => ∑ j, |M i j|) (Set.finite_range _).bddAbove i

theorem norm1_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : norm1 Mᵀ = normInf M := by
  unfold norm1 normInf; simp [Matrix.transpose_apply]

theorem normInf_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : normInf Mᵀ = norm1 M := by
  unfold norm1 normInf; simp [Matrix.transpose_apply]

/-- Schur test, squared form: `∥Mx∥² ≤ ∥M∥₁ ∥M∥∞ ∥x∥²`. -/
theorem mulVec_sq_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, (M *ᵥ x) i ^ 2 ≤ norm1 M * normInf M * ∑ j, x j ^ 2 := by
  have hrow : ∀ i, (M *ᵥ x) i ^ 2 ≤ normInf M * ∑ j, |M i j| * x j ^ 2 := by
    intro i
    have h1 : |(M *ᵥ x) i| ≤ ∑ j, |M i j| * |x j| := by
      simp only [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      simp [abs_mul]
    have h2 : (∑ j, |M i j| * |x j|) ^ 2 ≤ (∑ j, |M i j|) * ∑ j, |M i j| * x j ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt |M i j|)
        (fun j => Real.sqrt |M i j| * |x j|)
      have e1 : ∀ j, Real.sqrt |M i j| * (Real.sqrt |M i j| * |x j|) = |M i j| * |x j| := by
        intro j; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have e2 : ∀ j, Real.sqrt |M i j| ^ 2 = |M i j| := fun j => Real.sq_sqrt (abs_nonneg _)
      have e3 : ∀ j, (Real.sqrt |M i j| * |x j|) ^ 2 = |M i j| * x j ^ 2 := by
        intro j; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
      simp only [e1, e2, e3] at this
      exact this
    have h3 : 0 ≤ ∑ j, |M i j| * x j ^ 2 := Finset.sum_nonneg fun j _ => by positivity
    calc (M *ᵥ x) i ^ 2 = |(M *ᵥ x) i| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ j, |M i j| * |x j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (∑ j, |M i j|) * ∑ j, |M i j| * x j ^ 2 := h2
      _ ≤ normInf M * ∑ j, |M i j| * x j ^ 2 := mul_le_mul_of_nonneg_right (row_le_normInf M i) h3
  calc ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ i, normInf M * ∑ j, |M i j| * x j ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = normInf M * ∑ j, (∑ i, |M i j|) * x j ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul]
    _ ≤ normInf M * ∑ j, norm1 M * x j ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (normInf_nonneg M)
        exact mul_le_mul_of_nonneg_right (col_le_norm1 M j) (sq_nonneg _)
    _ = norm1 M * normInf M * ∑ j, x j ^ 2 := by rw [← Finset.mul_sum]; ring

/-- Schur test: `∥Mx∥ ≤ √(∥M∥₁ ∥M∥∞) ∥x∥` (Euclidean norms). -/
theorem nrm_mulVec_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    nrm (M *ᵥ x) ≤ Real.sqrt (norm1 M * normInf M) * nrm x := by
  unfold nrm
  rw [← Real.sqrt_mul (mul_nonneg (norm1_nonneg M) (normInf_nonneg M))]
  exact Real.sqrt_le_sqrt (mulVec_sq_le M x)

/-- Contraction form: `∥M∥₁ ≤ 1`, `∥M∥∞ ≤ 1` give `∥Mx∥ ≤ ∥x∥`. -/
theorem nrm_mulVec_le_of {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (h1 : norm1 M ≤ 1)
    (hinf : normInf M ≤ 1) (x : Fin n → ℝ) : nrm (M *ᵥ x) ≤ nrm x := by
  refine (nrm_mulVec_le M x).trans ?_
  have hs : Real.sqrt (norm1 M * normInf M) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact mul_le_one₀ h1 (normInf_nonneg M) hinf
  have : 0 ≤ nrm x := Real.sqrt_nonneg _
  nlinarith

/-- Squared contraction form. -/
theorem sum_sq_mulVec_le_of {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (h1 : norm1 M ≤ 1)
    (hinf : normInf M ≤ 1) (x : Fin n → ℝ) : ∑ i, (M *ᵥ x) i ^ 2 ≤ ∑ j, x j ^ 2 := by
  refine (mulVec_sq_le M x).trans ?_
  have : norm1 M * normInf M ≤ 1 := mul_le_one₀ h1 (normInf_nonneg M) hinf
  have h0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith


theorem nrm_sq {d : ℕ} (u : Fin d → ℝ) : nrm u ^ 2 = ∑ i, u i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem nrm_nonneg' {d : ℕ} (u : Fin d → ℝ) : 0 ≤ nrm u := Real.sqrt_nonneg _

theorem abs_dot_le {d : ℕ} (u v : Fin d → ℝ) : |dot u v| ≤ nrm u * nrm v := by
  unfold dot nrm
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem sum_sq_le_of_cube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ cube d) : ∑ i, x i ^ 2 ≤ d := by
  have : ∀ i, x i ^ 2 ≤ 1 := fun i => by
    have h0 := hx.1 i; have h1 := hx.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    nlinarith
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
    _ = d := by simp

theorem nrm_le_of_cube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ cube d) : nrm x ≤ Real.sqrt d :=
  Real.sqrt_le_sqrt (sum_sq_le_of_cube hx)

/-- The bilinear payoff of Section E.2: `f(x,y) = xᵀ(Dy + c)`, `∇ₓf = Dy + c`, `∇_y f = Dᵀx`. -/
noncomputable def bilFun {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) : MMFun d :=
  { f := fun x y => dot x (D *ᵥ y + c)
    gx := fun _ y => D *ᵥ y + c
    gy := fun x _ => Dᵀ *ᵥ x }

theorem dot_sub_split {d : ℕ} (x x' u u' : Fin d → ℝ) :
    dot x u - dot x' u' = dot (x - x') u + dot x' (u - u') := by
  unfold dot; rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]; ring

theorem bil_lipschitz {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1) :
    (bilFun D c).LipschitzOn (3 * Real.sqrt d) := by
  intro x hx y hy x' hx' y' hy'
  simp only [bilFun]
  rw [dot_sub_split]
  have hsub : D *ᵥ y + c - (D *ᵥ y' + c) = D *ᵥ (y - y') := by
    rw [Matrix.mulVec_sub]; abel
  rw [hsub]
  set A := nrm (x - x')
  set B := nrm (y - y')
  have hA : 0 ≤ A := nrm_nonneg' _
  have hB : 0 ≤ B := nrm_nonneg' _
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  -- ‖Dy + c‖ ≤ 2√d
  have hg : nrm (D *ᵥ y + c) ≤ 2 * Real.sqrt d := by
    have hsq : ∑ i, (D *ᵥ y + c) i ^ 2 ≤ 4 * d := by
      have e1 : ∀ i, (D *ᵥ y + c) i ^ 2 ≤ 2 * (D *ᵥ y) i ^ 2 + 2 * c i ^ 2 := fun i => by
        simp only [Pi.add_apply]; nlinarith [sq_nonneg ((D *ᵥ y) i - c i)]
      have e2 : ∑ i, (D *ᵥ y) i ^ 2 ≤ d := by
        refine (mulVec_sq_le D y).trans ?_
        have := sum_sq_le_of_cube hy
        have hn := mul_le_one₀ h1 (normInf_nonneg D) hinf
        have hn0 := mul_nonneg (norm1_nonneg D) (normInf_nonneg D)
        nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (y i)]
      have e3 : ∑ i, c i ^ 2 ≤ d := by
        have : ∀ i, c i ^ 2 ≤ 1 := fun i => by
          have := hc i; simp only [Set.mem_Icc] at this; nlinarith
        calc ∑ i, c i ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => this i
          _ = d := by simp
      calc ∑ i, (D *ᵥ y + c) i ^ 2 ≤ ∑ i, (2 * (D *ᵥ y) i ^ 2 + 2 * c i ^ 2) :=
            Finset.sum_le_sum fun i _ => e1 i
        _ = 2 * ∑ i, (D *ᵥ y) i ^ 2 + 2 * ∑ i, c i ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 4 * d := by linarith
    unfold nrm
    rw [show 2 * Real.sqrt d = Real.sqrt (4 * d) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hsq
  have hx'n : nrm x' ≤ Real.sqrt d := nrm_le_of_cube hx'
  have hDb : nrm (D *ᵥ (y - y')) ≤ B := nrm_mulVec_le_of D h1 hinf _
  have hn2 : nrm2 (x - x') (y - y') = Real.sqrt (A ^ 2 + B ^ 2) := by
    unfold nrm2; rw [nrm_sq, nrm_sq]
  rw [hn2]
  have key : 2 * A + B ≤ 3 * Real.sqrt (A ^ 2 + B ^ 2) := by
    rw [show 3 * Real.sqrt (A ^ 2 + B ^ 2) = Real.sqrt (9 * (A ^ 2 + B ^ 2)) by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (A - B), sq_nonneg (A + B), sq_nonneg (2 * B - A)]
  calc |dot (x - x') (D *ᵥ y + c) + dot x' (D *ᵥ (y - y'))|
      ≤ |dot (x - x') (D *ᵥ y + c)| + |dot x' (D *ᵥ (y - y'))| := abs_add_le _ _
    _ ≤ A * nrm (D *ᵥ y + c) + nrm x' * nrm (D *ᵥ (y - y')) :=
        add_le_add (abs_dot_le _ _) (abs_dot_le _ _)
    _ ≤ A * (2 * Real.sqrt d) + Real.sqrt d * B := by
        have := nrm_nonneg' (D *ᵥ (y - y'))
        gcongr
    _ = Real.sqrt d * (2 * A + B) := by ring
    _ ≤ Real.sqrt d * (3 * Real.sqrt (A ^ 2 + B ^ 2)) := mul_le_mul_of_nonneg_left key hsd
    _ = 3 * Real.sqrt d * Real.sqrt (A ^ 2 + B ^ 2) := by ring

theorem bil_smooth {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1) : (bilFun D c).SmoothOn 1 := by
  intro x _ y _ x' _ y' _
  simp only [bilFun]
  have e1 : D *ᵥ y + c - (D *ᵥ y' + c) = D *ᵥ (y - y') := by rw [Matrix.mulVec_sub]; abel
  have e2 : Dᵀ *ᵥ x - Dᵀ *ᵥ x' = Dᵀ *ᵥ (x - x') := by rw [Matrix.mulVec_sub]
  rw [e1, e2, one_mul]
  unfold nrm2
  apply Real.sqrt_le_sqrt
  have hn := mul_le_one₀ h1 (normInf_nonneg D) hinf
  have hn' : norm1 Dᵀ * normInf Dᵀ ≤ 1 := by
    rw [norm1_transpose, normInf_transpose, mul_comm]; exact hn
  have hn0 := mul_nonneg (norm1_nonneg D) (normInf_nonneg D)
  have hn0' := mul_nonneg (norm1_nonneg Dᵀ) (normInf_nonneg Dᵀ)
  have a1 := mulVec_sq_le D (y - y')
  have a2 := mulVec_sq_le Dᵀ (x - x')
  have s1 : 0 ≤ ∑ i, (y - y') i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have s2 : 0 ≤ ∑ i, (x - x') i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

theorem bil_gradient {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ) :
    (bilFun D c).GradientOn := fun p _ => (bil_hasFDerivAt D c p).hasFDerivWithinAt

theorem bil_promise {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1) :
    (bilFun D c).Promise (3 * Real.sqrt d) 1 :=
  ⟨bil_lipschitz D c hc h1 hinf, bil_smooth D c h1 hinf, bil_gradient D c⟩

theorem promise_mono {d : ℕ} (M : MMFun d) {G G' L L' : ℝ} (h : M.Promise G L) (hG : G ≤ G')
    (hL : L ≤ L') : M.Promise G' L' := by
  refine ⟨fun x hx y hy x' hx' y' hy' => (h.1 x hx y hy x' hx' y' hy').trans ?_,
    fun x hx y hy x' hx' y' hy' => (h.2.1 x hx y hy x' hx' y' hy').trans ?_, h.2.2⟩
  · exact mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)

end CoupledMinMaxHardness.IND

open CoupledMinMaxHardness in
theorem solution {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hD : ∀ i j, D i j ∈ Set.Icc (-1 : ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1) :
    ({ f := fun x y => dot x (D *ᵥ y + c)
       gx := fun _ y => D *ᵥ y + c
       gy := fun x _ => Dᵀ *ᵥ x } : MMFun d).Promise (3 * Real.sqrt d) 1 :=
  CoupledMinMaxHardness.IND.bil_promise D c hc h1 hinf
