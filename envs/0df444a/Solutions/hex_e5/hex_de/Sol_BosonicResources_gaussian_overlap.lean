-- Prove2me | solution 1 for BosonicResources.gaussian_overlap
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T08:26:26.613717+00:00
-- url     : https://prove2.me/submissions/c5393378-8a17-49a8-8f4f-26a36b74d9ed

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Theorems.hex_06.hex_cc.Thm_BosonicResources_weyl_parseval
import Theorems.hex_82.hex_4d.Thm_BosonicResources_gaussian_quadratic_fourier
import Theorems.hex_60.hex_4a.Thm_BosonicResources_gaussian_integrable_posDef
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory
open scoped Matrix

open BosonicResources

open QAlgorithms.Papers.Independent.Support50.P14
  (GaussianAt CompleteMoments oscillatorCharacteristic varianceForm meanForm)

noncomputable section

/-!
# The overlap `Tr(ρ₁ρ₂)` of two Gaussian states

For Gaussian states `ρᵢ = ρ(μᵢ, Sᵢ)` on `n` modes,
`Tr(ρ₁ρ₂) = det(S₁+S₂)^{-1/2} · exp(−½ (μ₁−μ₂)ᵀ (S₁+S₂)⁻¹ (μ₁−μ₂))`.

Proof.
1. A density operator is Hermitian, so `Tr(ρ₁ρ₂) = Tr(ρ₁ρ₂†) = ∑_u ∑_v (ρ₁)_{uv} conj((ρ₂)_{uv})`.
2. By the Parseval identity for Weyl characteristic functions,
   `(2π)ⁿ Tr(ρ₁ρ₂†) = ∫_{ℝ²ⁿ} χ₁(ξ) conj(χ₂(ξ)) dξ`.
3. For Gaussian states `χᵢ(ξ) = exp(−½ ξᵀSᵢξ + i μᵢ·ξ)`, so the integrand is
   `exp(−½ ξᵀ(S₁+S₂)ξ + i (μ₁−μ₂)·ξ)`.
4. Parseval for the pair `(ρᵢ, ρᵢ)` shows that `|χᵢ|² = exp(−ξᵀSᵢξ)` is integrable, which forces the symmetric
   matrix `Sᵢ` to be positive definite; hence `S₁+S₂` is positive definite.
5. The Gaussian integral is `√((2π)^{2n} / det(S₁+S₂)) · exp(−½ (μ₁−μ₂)ᵀ(S₁+S₂)⁻¹(μ₁−μ₂))`, and
   `√((2π)^{2n}/d) = (2π)ⁿ/√d`.
6. Dividing by `(2π)ⁿ` gives the claim.

The only bookkeeping is the relabelling of the `2n` quadratures: the characteristic function uses interleaved labels
`Fin n × Fin 2`, the statement grouped labels `Fin n ⊕ Fin n`; determinant and inverse quadratic form are invariant
under the relabelling `qidx`.

No purity assumption is needed.
-/

/-! ### Hermiticity of density operators -/

/-- Diagonal entries of a density operator are real and non-negative. -/
private lemma dens_diag {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i : A) :
    (X i i).im = 0 ∧ 0 ≤ (X i i).re := by
  classical
  have h := hX.2.1 {i} (Pi.single i 1)
  simpa using h

/-- A density operator is Hermitian: the quadratic form on vectors supported on `{i, j}` is real; test it on
`e_i + e_j` and on `e_i + i e_j`. -/
private lemma dens_herm {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    X j i = star (X i j) := by
  classical
  by_cases hij : i = j
  · subst hij
    exact (Complex.conj_eq_iff_im.mpr (dens_diag hX i).1).symm
  · have hji : j ≠ i := fun h => hij h.symm
    have hii := (dens_diag hX i).1
    have hjj := (dens_diag hX j).1
    have h1 := (hX.2.1 {i, j} (fun k => if k = i then 1 else if k = j then 1 else 0)).1
    have h2 := (hX.2.1 {i, j} (fun k => if k = i then 1 else if k = j then Complex.I else 0)).1
    simp [Finset.sum_pair hij, hji] at h1 h2
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith

/-! ### The relabelling of quadratures -/

/-- The bijection from interleaved quadrature labels `(j, 0) = q̂_j`, `(j, 1) = p̂_j` to grouped labels
`inl j = q̂_j`, `inr j = p̂_j`. -/
private def qidx (n : ℕ) : Fin n × Fin 2 ≃ Fin n ⊕ Fin n where
  toFun a := if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1
  invFun s := Sum.elim (fun j => (j, 0)) (fun j => (j, 1)) s
  left_inv := by
    rintro ⟨j, k⟩
    fin_cases k <;> simp
  right_inv := by
    rintro (j | j) <;> simp

private lemma qidx_apply (n : ℕ) (a : Fin n × Fin 2) :
    qidx n a = if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1 := rfl

/-! ### The characteristic function of a Gaussian state in matrix form -/

/-- The characteristic function of the Gaussian state `ρ(μ, S)` is
`χ(ξ) = exp(−½ ξᵀ S' ξ + i μ'·ξ)`, with `S'`, `μ'` the covariance and the mean in interleaved labels. -/
private lemma gaussian_char {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S)
    (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic ρ.coefficients ξ =
      Complex.exp (((-(1 / 2) * (ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ)) : ℝ) : ℂ) +
        Complex.I * (((μ ∘ qidx n) ⬝ᵥ ξ : ℝ) : ℂ)) := by
  have hv : -varianceForm
      (fun a b : Fin n × Fin 2 => 2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
        (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) ξ / 4 =
      -(1 / 2) * (ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ)) := by
    have hv2 : varianceForm
        (fun a b : Fin n × Fin 2 => 2 * S (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)
          (if b.2 = 0 then Sum.inl b.1 else Sum.inr b.1)) ξ =
        2 * (ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ)) := by
      simp only [varianceForm, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, qidx_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hv2]
    ring
  have hm : meanForm (fun a : Fin n × Fin 2 => μ (if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1)) ξ =
      (μ ∘ qidx n) ⬝ᵥ ξ := by
    simp only [meanForm, dotProduct, Function.comp_apply, qidx_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hχ := h.2 ξ
  rw [hv, hm] at hχ
  exact hχ

/-- The covariance matrix of a Gaussian state is symmetric (in interleaved labels). -/
private lemma gaussian_symm {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S) :
    (S.submatrix (qidx n) (qidx n)).IsSymm := by
  have hsym := h.1.2.1
  refine Matrix.IsSymm.ext fun a b => ?_
  have hab : 2 * S (qidx n b) (qidx n a) = 2 * S (qidx n a) (qidx n b) :=
    congrFun (congrFun hsym a) b
  show S (qidx n b) (qidx n a) = S (qidx n a) (qidx n b)
  linarith

/-- `χ₁(ξ) · conj χ₂(ξ)` for two Gaussian states: a Gaussian function with quadratic form `S₁ + S₂` and linear
phase `μ₁ − μ₂`. -/
private lemma gaussian_char_mul {n : ℕ} {ρ₁ ρ₂ : State (Occupation (Fin n))}
    {μ₁ μ₂ : Fin n ⊕ Fin n → ℝ} {S₁ S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h₁ : IsGaussianState ρ₁ μ₁ S₁) (h₂ : IsGaussianState ρ₂ μ₂ S₂) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic ρ₁.coefficients ξ * star (oscillatorCharacteristic ρ₂.coefficients ξ) =
      Complex.exp (((-(1 / 2) * (ξ ⬝ᵥ (((S₁ + S₂).submatrix (qidx n) (qidx n)) *ᵥ ξ)) : ℝ) : ℂ) +
        Complex.I * ((((μ₁ - μ₂) ∘ qidx n) ⬝ᵥ ξ : ℝ) : ℂ)) := by
  rw [gaussian_char h₁, gaussian_char h₂, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have e1 : (S₁ + S₂).submatrix (qidx n) (qidx n) =
      S₁.submatrix (qidx n) (qidx n) + S₂.submatrix (qidx n) (qidx n) := rfl
  have e2 : (μ₁ - μ₂) ∘ qidx n = μ₁ ∘ qidx n - μ₂ ∘ qidx n := rfl
  rw [e1, e2, Matrix.add_mulVec, dotProduct_add, sub_dotProduct]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- `|χ(ξ)|² = exp(−ξᵀ S' ξ)` for a Gaussian state. -/
private lemma gaussian_char_self {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S)
    (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic ρ.coefficients ξ * star (oscillatorCharacteristic ρ.coefficients ξ) =
      ((Real.exp (-(ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ))) : ℝ) : ℂ) := by
  rw [gaussian_char h, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The covariance matrix of a Gaussian state is positive definite: by Parseval `|χ|² = exp(−ξᵀ S' ξ)` is
integrable, and an integrable Gaussian-type function has a positive definite quadratic form. -/
private lemma gaussian_posDef {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S) :
    (S.submatrix (qidx n) (qidx n)).PosDef := by
  refine gaussian_integrable_posDef _ (gaussian_symm h) ?_
  have hint := (weyl_parseval ρ.coefficients ρ.coefficients ρ.density.1 ρ.density.1).2.2.2.2.1
  have hfun : (fun ξ : Fin n × Fin 2 → ℝ =>
      oscillatorCharacteristic ρ.coefficients ξ * star (oscillatorCharacteristic ρ.coefficients ξ)) =
      fun ξ => ((Real.exp (-(ξ ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ ξ))) : ℝ) : ℂ) :=
    funext fun ξ => gaussian_char_self h ξ
  rw [hfun] at hint
  have hre := hint.re
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hre
  exact hre

/-! ### Numerical bookkeeping -/

/-- `√((2π)^{2n} / d) = (2π)ⁿ / √d`. -/
private lemma sqrt_pow_card_div (n : ℕ) (d : ℝ) :
    Real.sqrt ((2 * Real.pi) ^ Fintype.card (Fin n × Fin 2) / d) = (2 * Real.pi) ^ n / Real.sqrt d := by
  have hpos : (0 : ℝ) ≤ (2 * Real.pi) ^ n := by positivity
  have hcard : Fintype.card (Fin n × Fin 2) = 2 * n := by
    simp [Fintype.card_prod, mul_comm]
  rw [hcard, mul_comm 2 n, pow_mul, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hpos]

/-- The quadratic form of the inverse matrix is invariant under relabelling. -/
private lemma inv_form_reindex {n : ℕ} (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (μ : Fin n ⊕ Fin n → ℝ) :
    (μ ∘ qidx n) ⬝ᵥ ((S.submatrix (qidx n) (qidx n))⁻¹ *ᵥ (μ ∘ qidx n)) = μ ⬝ᵥ (S⁻¹ *ᵥ μ) := by
  rw [Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv]
  have hcomp : (μ ∘ qidx n) ∘ (qidx n).symm = μ := by
    funext s
    simp
  rw [hcomp, comp_equiv_dotProduct_comp_equiv]

/-! ### The statement -/

/-- Undo the relabelling: positive definiteness in grouped labels. -/
private lemma posDef_of_submatrix {n : ℕ} {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h : (S.submatrix (qidx n) (qidx n)).PosDef) : S.PosDef := by
  have h' := h.submatrix (qidx n).symm.injective
  have e : (S.submatrix (qidx n) (qidx n)).submatrix (qidx n).symm (qidx n).symm = S := by
    ext a b
    simp
  rwa [e] at h'

theorem solution {n : ℕ} (ρ₁ ρ₂ : State (Occupation (Fin n))) (μ₁ μ₂ : Fin n ⊕ Fin n → ℝ)
    (S₁ S₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (h₁ : IsGaussianState ρ₁ μ₁ S₁) (h₂ : IsGaussianState ρ₂ μ₂ S₂) :
    S₁.PosDef ∧ S₂.PosDef ∧
    (∀ u : Occupation (Fin n), Summable (fun v : Occupation (Fin n) =>
      ρ₁.coefficients u v * ρ₂.coefficients v u)) ∧
    Summable (fun u : Occupation (Fin n) => ∑' v : Occupation (Fin n),
      ρ₁.coefficients u v * ρ₂.coefficients v u) ∧
    ∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n), ρ₁.coefficients u v * ρ₂.coefficients v u =
      ((1 / Real.sqrt (S₁ + S₂).det *
        Real.exp (-(1 / 2) * ((μ₁ - μ₂) ⬝ᵥ ((S₁ + S₂)⁻¹ *ᵥ (μ₁ - μ₂)))) : ℝ) : ℂ) := by
  obtain ⟨_, _, hrow, hcol, _, hpar⟩ :=
    weyl_parseval ρ₁.coefficients ρ₂.coefficients ρ₁.density.1 ρ₂.density.1
  -- Hermiticity of `ρ₂`: `Tr(ρ₁ρ₂) = Tr(ρ₁ρ₂†)`, term by term.
  have hterm : ∀ u v : Occupation (Fin n),
      ρ₁.coefficients u v * ρ₂.coefficients v u = ρ₁.coefficients u v * star (ρ₂.coefficients u v) :=
    fun u v => by rw [dens_herm ρ₂.density u v]
  have hfun1 : ∀ u : Occupation (Fin n), (fun v : Occupation (Fin n) =>
      ρ₁.coefficients u v * ρ₂.coefficients v u) =
      fun v => ρ₁.coefficients u v * star (ρ₂.coefficients u v) := fun u => funext (hterm u)
  have hsum : ∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n),
      ρ₁.coefficients u v * ρ₂.coefficients v u =
      ∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n),
        ρ₁.coefficients u v * star (ρ₂.coefficients u v) :=
    tsum_congr fun u => tsum_congr fun v => hterm u v
  refine ⟨posDef_of_submatrix (gaussian_posDef h₁), posDef_of_submatrix (gaussian_posDef h₂),
    fun u => by rw [hfun1 u]; exact hrow u, ?_, ?_⟩
  · have e : (fun u : Occupation (Fin n) => ∑' v : Occupation (Fin n),
        ρ₁.coefficients u v * ρ₂.coefficients v u) =
        fun u => ∑' v : Occupation (Fin n), ρ₁.coefficients u v * star (ρ₂.coefficients u v) :=
      funext fun u => tsum_congr fun v => hterm u v
    rw [e]
    exact hcol
  rw [hsum]
  -- the integrand of the Parseval identity is a Gaussian function
  have hfun : (fun ξ : Fin n × Fin 2 → ℝ =>
      oscillatorCharacteristic ρ₁.coefficients ξ *
        star (oscillatorCharacteristic ρ₂.coefficients ξ)) =
      fun ξ => Complex.exp
        (((-(1 / 2) * (ξ ⬝ᵥ (((S₁ + S₂).submatrix (qidx n) (qidx n)) *ᵥ ξ)) : ℝ) : ℂ) +
          Complex.I * ((((μ₁ - μ₂) ∘ qidx n) ⬝ᵥ ξ : ℝ) : ℂ)) :=
    funext fun ξ => gaussian_char_mul h₁ h₂ ξ
  -- positive definiteness of `S₁ + S₂`
  have hpd : ((S₁ + S₂).submatrix (qidx n) (qidx n)).PosDef := by
    have e1 : (S₁ + S₂).submatrix (qidx n) (qidx n) =
        S₁.submatrix (qidx n) (qidx n) + S₂.submatrix (qidx n) (qidx n) := rfl
    rw [e1]
    exact (gaussian_posDef h₁).add (gaussian_posDef h₂)
  -- the Gaussian integral, and the relabelling of determinant and inverse quadratic form
  have hgauss := (gaussian_quadratic_fourier _ hpd ((μ₁ - μ₂) ∘ qidx n)).2
  rw [hfun, hgauss, sqrt_pow_card_div, Matrix.det_submatrix_equiv_self, inv_form_reindex] at hpar
  -- divide by `(2π)ⁿ`
  have hpi : (((2 * Real.pi) ^ n : ℝ) : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
    exact_mod_cast hpos.ne'
  apply mul_left_cancel₀ hpi
  rw [← hpar]
  push_cast
  ring
