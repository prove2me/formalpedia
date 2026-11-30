-- Prove2me | solution 1 for BosonicResources.gaussian_measurement_law
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T17:34:25.829001+00:00
-- url     : https://prove2.me/submissions/23c3a61e-647f-46e6-a02a-5d36b9c05493

import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density
import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_55.hex_1b.Def_BosonicResources_IsGaussianMeasurement
import Theorems.hex_06.hex_cc.Thm_BosonicResources_weyl_parseval
import Theorems.hex_9b.hex_b3.Thm_BosonicLearn_born_truncation
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic varianceForm meanForm)
open QAlgorithms.RealRegisters (Hilbert)

noncomputable section

/-!
# Born rule for a Gaussian measurement: the outcome density is `(2π)⁻ⁿ Tr(ρ(ξ,V) ρ)`

Notation: `σ_ξ = seed ξ = ρ(ξ, V)`, `c = (2π)⁻ⁿ`, `T(ξ) = Tr(σ_ξ ρ) = ∑_u ∑_v (σ_ξ)_{uv} ρ_{vu}`,
`T_F(ξ) = ∑_{u,v ∈ F} (σ_ξ)_{uv} ρ_{vu}` for a finite set `F` of Fock indices, and similarly `Tr(Eρ)`, `Tr_F(Eρ)` for
an effect `E`. The hypothesis is `P(B)_{uv} = c ∫_B (σ_ξ)_{uv} dξ`.

1. *Densities are effects* (`dens_effB`). A density operator `X` satisfies `|X_{ij}|² ≤ X_{ii} X_{jj}` (`dens_cs`),
   hence `⟨z, X z⟩ ≤ (∑ᵢ |zᵢ| √X_{ii})² ≤ ‖z‖² Tr X = ‖z‖²` on finitely supported `z`. So every `σ_ξ` satisfies the
   effect bounds of `FockPOVM.effect_form`, exactly as every `P(B)` does.
2. *Regularity in `ξ`* (`entry_eq_integral`, `entry_continuous`). By the Parseval identity for characteristic
   functions applied to `σ` and a matrix unit `|u⟩⟨v|`, `σ_{uv} = c ∫ χ_σ(η) conj(χ_{|u⟩⟨v|}(η)) dη`. For `σ = σ_ξ`,
   `χ(η) = exp(−½ ηᵀVη + i ξ·η)`: the modulus of the integrand does not depend on `ξ`, so by dominated convergence
   `ξ ↦ (σ_ξ)_{uv}` is continuous, in particular measurable.
3. *Integrability in `ξ`* (`diag_integrable`, `entry_integrable`). `c ∫ (σ_ξ)_{uu} dξ = P(ℝ²ⁿ)_{uu} = 1 ≠ 0`, and a
   non-zero Bochner integral forces integrability; `|(σ_ξ)_{uv}| ≤ (σ_ξ)_{uu} + (σ_ξ)_{vv}` gives the off-diagonal
   entries.
4. *Truncated Born sums* (`trunc_born`). By linearity of the integral, `Tr_F(P(B) ρ) = c ∫_B T_F(ξ) dξ`.
5. *Uniform truncation* (`born_truncation`). For every `η > 0` there is a finite `F₀` with
   `|Tr(E ρ) − Tr_{F₀}(E ρ)| ≤ η` for **all** effects `E` at once; by step 1 this applies both to `E = P(B)` (all
   measurable `B`) and to `E = σ_ξ` (all `ξ`). Hence `g = c · Re T_{F₀}` is an integrable function with
   `|c · Re T − g| ≤ cη` everywhere and `|Re Tr(P(B)ρ) − ∫_B g| ≤ η` for every measurable `B`.
6. *From uniform approximation to the density* (`measure_eq_withDensity_of_uniform`). If `ν(B) = p(B)`, `t ≥ 0`, and
   for every `η > 0` there is an integrable `g` with `|t − g| ≤ η` and `|p(B) − ∫_B g| ≤ η` for all `B`, then on every
   set of finite measure `|∫_B t − p(B)| ≤ η (1 + μ(B))`, so `∫_B t = p(B)`; the two measures `ν` and `t·μ` agree on
   sets of finite `μ`-measure, hence everywhere by `σ`-finiteness.
7. *Conclusion* (`solution`): step 6 with `μ` = Lebesgue measure, `ν = P.law ρ`, `t = c · Re T` (non-negative by
   `born_truncation`), `p(B) = Re Tr(P(B) ρ)` (the Born rule `law_born`).
-/

/-! ### Density operators satisfy the effect bounds -/

/-- The bounds of `FockPOVM.effect_form` (the hypothesis of `born_truncation`). -/
private abbrev EffB {I : Type} (E : Matrix I I ℂ) : Prop :=
  ∀ (s : Finset I) (z : I → ℂ),
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * E i j * z j).im = 0 ∧
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * E i j * z j).re ∧
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * E i j * z j).re ≤ ∑ i ∈ s, ‖z i‖ ^ 2

/-- Diagonal entries of a density operator are real and non-negative. -/
private lemma dens_diag {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i : A) :
    (X i i).im = 0 ∧ 0 ≤ (X i i).re := by
  classical
  have h := hX.2.1 {i} (Pi.single i 1)
  simpa using h

/-- A density operator is Hermitian. -/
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

/-- The two-point Cauchy–Schwarz inequality `|X i j|² ≤ X i i * X j j` for a density operator. -/
private lemma dens_cs {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    ‖X i j‖ ^ 2 ≤ (X i i).re * (X j j).re := by
  classical
  by_cases hij : i = j
  · subst hij
    have him := (dens_diag hX i).1
    have : ‖X i i‖ ^ 2 = (X i i).re * (X i i).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
      ring
    rw [this]
  · have hji : j ≠ i := fun h => hij h.symm
    have ha := (dens_diag hX i).2
    have hc := (dens_diag hX j).2
    have hai := (dens_diag hX i).1
    have hci := (dens_diag hX j).1
    have hh := dens_herm hX i j
    set a := (X i i).re with ha_def
    set c := (X j j).re with hc_def
    set t := ‖X i j‖ ^ 2 with ht_def
    have ht : 0 ≤ t := by positivity
    -- the quadratic form at `z i = X i j`, `z j = -l`
    have key : ∀ l : ℝ, 0 ≤ t * a - 2 * l * t + l ^ 2 * c := by
      intro l
      have h1 := (hX.2.1 {i, j} (fun k => if k = i then X i j else if k = j then -(l : ℂ) else 0)).2
      rw [Finset.sum_pair hij, Finset.sum_pair hij, Finset.sum_pair hij] at h1
      simp only [if_true, hji, if_false, hh] at h1
      have e : (star (X i j) * X i i * X i j + star (X i j) * X i j * -(l : ℂ) +
          (star (-(l : ℂ)) * star (X i j) * X i j + star (-(l : ℂ)) * X j j * -(l : ℂ))).re =
          t * a - 2 * l * t + l ^ 2 * c := by
        have e1 : star (X i j) * X i j = ((t : ℝ) : ℂ) := by
          rw [ht_def, Complex.star_def, Complex.conj_mul']
          push_cast
          rfl
        have e2 : X i i = ((a : ℝ) : ℂ) := Complex.ext rfl (by simpa using hai)
        have e3 : X j j = ((c : ℝ) : ℂ) := Complex.ext rfl (by simpa using hci)
        have e4 : star (X i j) * X i i * X i j = ((t * a : ℝ) : ℂ) := by
          rw [mul_right_comm, e1, e2]
          push_cast
          ring
        rw [e4, e1, mul_assoc (star (-(l : ℂ))), e1, e3]
        simp
        ring
      rw [e] at h1
      exact h1
    rcases ha.eq_or_lt with ha0 | hapos
    · -- `a = 0`
      rw [← ha0, zero_mul]
      by_contra hcon
      rw [not_le] at hcon
      have h1 := key (t / (c + 1))
      rw [← ha0] at h1
      have hc1 : 0 < c + 1 := by linarith
      have h2 : t * 0 - 2 * (t / (c + 1)) * t + (t / (c + 1)) ^ 2 * c =
          -(t ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
        field_simp
        ring
      rw [h2] at h1
      have h3 : -(t ^ 2 * (c + 2)) / (c + 1) ^ 2 < 0 := by
        apply div_neg_of_neg_of_pos
        · have : 0 < t ^ 2 * (c + 2) := by positivity
          linarith
        · positivity
      linarith
    · have h1 := key a
      have h2 : t * a - 2 * a * t + a ^ 2 * c = a * (a * c - t) := by ring
      rw [h2] at h1
      have h3 : 0 ≤ a * c - t := by
        by_contra hcon
        rw [not_le] at hcon
        have := mul_neg_of_pos_of_neg hapos hcon
        linarith
      linarith

private lemma dens_diag_sum_le {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (s : Finset A) :
    ∑ i ∈ s, (X i i).re ≤ 1 := by
  rw [← hX.2.2.2]
  exact hX.2.2.1.sum_le_tsum s fun i _ => (dens_diag hX i).2

private lemma dens_entry_le_sqrt {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    ‖X i j‖ ≤ Real.sqrt (X i i).re * Real.sqrt (X j j).re := by
  rw [← Real.sqrt_mul (dens_diag hX i).2]
  exact Real.le_sqrt_of_sq_le (dens_cs hX i j)

/-- An off-diagonal entry of a density operator is dominated by the two diagonal entries. -/
private lemma dens_entry_le_add {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    ‖X i j‖ ≤ (X i i).re + (X j j).re := by
  have h := dens_cs hX i j
  have ha := (dens_diag hX i).2
  have hc := (dens_diag hX j).2
  by_contra hcon
  rw [not_le] at hcon
  have h2 : ((X i i).re + (X j j).re) ^ 2 < ‖X i j‖ ^ 2 :=
    pow_lt_pow_left₀ hcon (by positivity) two_ne_zero
  nlinarith

/-- A density operator satisfies the effect bounds `0 ≤ ⟨z, X z⟩ ≤ ⟨z, z⟩`. -/
private lemma dens_effB {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) : EffB X := by
  intro s z
  refine ⟨(hX.2.1 s z).1, (hX.2.1 s z).2, ?_⟩
  calc (∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j).re
      ≤ ‖∑ i ∈ s, ∑ j ∈ s, star (z i) * X i j * z j‖ := Complex.re_le_norm _
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖z i‖ * ‖X i j‖ * ‖z j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (‖z i‖ * Real.sqrt (X i i).re) * (‖z j‖ * Real.sqrt (X j j).re) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h := dens_entry_le_sqrt hX i j
        have h1 := mul_le_mul_of_nonneg_left h (norm_nonneg (z i))
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (z j))
        calc ‖z i‖ * ‖X i j‖ * ‖z j‖
            ≤ ‖z i‖ * (Real.sqrt (X i i).re * Real.sqrt (X j j).re) * ‖z j‖ := h2
          _ = (‖z i‖ * Real.sqrt (X i i).re) * (‖z j‖ * Real.sqrt (X j j).re) := by ring
    _ = (∑ i ∈ s, ‖z i‖ * Real.sqrt (X i i).re) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
    _ ≤ (∑ i ∈ s, ‖z i‖ ^ 2) * ∑ i ∈ s, (Real.sqrt (X i i).re) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
    _ ≤ (∑ i ∈ s, ‖z i‖ ^ 2) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => by positivity)
        calc ∑ i ∈ s, (Real.sqrt (X i i).re) ^ 2 = ∑ i ∈ s, (X i i).re :=
              Finset.sum_congr rfl fun i _ => Real.sq_sqrt (dens_diag hX i).2
          _ ≤ 1 := dens_diag_sum_le hX s
    _ = ∑ i ∈ s, ‖z i‖ ^ 2 := mul_one _

/-! ### The relabelling of quadratures and the Gaussian characteristic function -/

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

/-- The modulus of the characteristic function of a Gaussian state does not depend on the mean. -/
private lemma gaussian_char_norm {n : ℕ} {ρ : State (Occupation (Fin n))} {μ : Fin n ⊕ Fin n → ℝ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (h : IsGaussianState ρ μ S)
    (η : Fin n × Fin 2 → ℝ) :
    ‖oscillatorCharacteristic ρ.coefficients η‖ =
      Real.exp (-(1 / 2) * (η ⬝ᵥ ((S.submatrix (qidx n) (qidx n)) *ᵥ η))) := by
  rw [gaussian_char h, Complex.norm_exp]
  simp

/-! ### Matrix units and the inversion formula for the entries of a trace-class array -/

/-- The matrix unit `|u⟩⟨v|`. -/
private def mUnit {I : Type} [DecidableEq I] (u v : I) : Matrix I I ℂ :=
  fun a b => if a = u ∧ b = v then 1 else 0

private lemma mUnit_traceClass {I : Type} [DecidableEq I] (u v : I) : IsTraceClass (mUnit u v) := by
  refine ⟨{ left := fun k => if k = 0 then (lp.single 2 u (1 : ℂ) : Hilbert I) else 0
            right := fun k => if k = 0 then (lp.single 2 v (1 : ℂ) : Hilbert I) else 0
            summable := ?_
            coefficients := ?_ }⟩
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk' : k ≠ 0 := by simpa using hk
    simp [hk']
  · intro i j
    rw [tsum_eq_single 0 (fun k hk => by simp [hk])]
    simp only [if_true, mUnit, lp.single_apply]
    by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi, hj]

/-- Pairing against a matrix unit picks out one entry. -/
private lemma mUnit_pairing {I : Type} [DecidableEq I] (X : Matrix I I ℂ) (u v : I) :
    ∑' a, ∑' b, X a b * star (mUnit u v a b) = X u v := by
  rw [tsum_eq_single u, tsum_eq_single v]
  · simp [mUnit]
  · intro b hb
    simp [mUnit, hb]
  · intro a ha
    have h0 : ∀ b, X a b * star (mUnit u v a b) = 0 := fun b => by simp [mUnit, ha]
    rw [tsum_congr h0, tsum_zero]

/-- The inversion formula: an entry of a density operator is the integral of its characteristic function against the
conjugated characteristic function of a matrix unit. -/
private lemma entry_eq_integral {n : ℕ} (σ : State (Occupation (Fin n))) (u v : Occupation (Fin n)) :
    Integrable (fun η : Fin n × Fin 2 → ℝ => oscillatorCharacteristic σ.coefficients η *
      star (oscillatorCharacteristic (mUnit u v) η)) ∧
    σ.coefficients u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      ∫ η : Fin n × Fin 2 → ℝ, oscillatorCharacteristic σ.coefficients η *
        star (oscillatorCharacteristic (mUnit u v) η) := by
  obtain ⟨-, -, -, -, hint, hpar⟩ :=
    weyl_parseval σ.coefficients (mUnit u v) σ.density.1 (mUnit_traceClass u v)
  refine ⟨hint, ?_⟩
  rw [hpar, mUnit_pairing, ← mul_assoc, ← Complex.ofReal_mul]
  have hpos : (0 : ℝ) < (2 * Real.pi) ^ n := by positivity
  rw [one_div_mul_cancel hpos.ne', Complex.ofReal_one, one_mul]

/-- The entries of the Gaussian states `ρ(ξ, V)` depend continuously on the mean `ξ`. -/
private lemma entry_continuous {n : ℕ} (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (hseed : ∀ ξ, IsGaussianState (seed ξ) (WithLp.ofLp ξ) V) (u v : Occupation (Fin n)) :
    Continuous (fun ξ => (seed ξ).coefficients u v) := by
  have h1 : (fun ξ => (seed ξ).coefficients u v) = fun ξ => ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
      ∫ η : Fin n × Fin 2 → ℝ, oscillatorCharacteristic (seed ξ).coefficients η *
        star (oscillatorCharacteristic (mUnit u v) η) :=
    funext fun ξ => (entry_eq_integral (seed ξ) u v).2
  rw [h1]
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun η => ‖oscillatorCharacteristic (seed 0).coefficients η *
    star (oscillatorCharacteristic (mUnit u v) η)‖) ?_ ?_ ?_ ?_
  · intro ξ
    exact (entry_eq_integral (seed ξ) u v).1.aestronglyMeasurable
  · intro ξ
    refine Filter.Eventually.of_forall fun η => ?_
    rw [norm_mul, norm_mul, gaussian_char_norm (hseed ξ), gaussian_char_norm (hseed 0)]
  · exact (entry_eq_integral (seed 0) u v).1.norm
  · refine Filter.Eventually.of_forall fun η => ?_
    have h2 : (fun ξ => oscillatorCharacteristic (seed ξ).coefficients η *
        star (oscillatorCharacteristic (mUnit u v) η)) = fun ξ =>
        Complex.exp (((-(1 / 2) * (η ⬝ᵥ ((V.submatrix (qidx n) (qidx n)) *ᵥ η)) : ℝ) : ℂ) +
          Complex.I * ((((WithLp.ofLp ξ) ∘ qidx n) ⬝ᵥ η : ℝ) : ℂ)) *
          star (oscillatorCharacteristic (mUnit u v) η) :=
      funext fun ξ => by rw [gaussian_char (hseed ξ)]
    rw [h2]
    simp only [dotProduct, Function.comp_apply]
    fun_prop

/-! ### Integrability of the entries of the seed family over the outcome space -/

/-- Diagonal entries: `(2π)⁻ⁿ ∫ ρ(ξ,V)_{uu} dξ = P(ℝ²ⁿ)_{uu} = 1 ≠ 0`, and a non-zero Bochner integral forces
integrability. -/
private lemma diag_integrable {n : ℕ}
    (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (heff : ∀ B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet B → ∀ u v : Occupation (Fin n),
      P.effect B u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ in B, (seed ξ).coefficients u v)
    (u : Occupation (Fin n)) :
    Integrable (fun ξ => (seed ξ).coefficients u u) volume := by
  by_contra h
  have h1 := heff Set.univ MeasurableSet.univ u u
  rw [P.effect_univ, Matrix.one_apply_eq, Measure.restrict_univ, integral_undef h, mul_zero] at h1
  exact one_ne_zero h1

/-- All entries: an off-diagonal entry is continuous in `ξ` and dominated by the two diagonal entries. -/
private lemma entry_integrable {n : ℕ}
    (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (hseed : ∀ ξ, IsGaussianState (seed ξ) (WithLp.ofLp ξ) V)
    (heff : ∀ B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet B → ∀ u v : Occupation (Fin n),
      P.effect B u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ in B, (seed ξ).coefficients u v)
    (u v : Occupation (Fin n)) :
    Integrable (fun ξ => (seed ξ).coefficients u v) volume := by
  have hu := (diag_integrable P seed heff u).re
  have hv := (diag_integrable P seed heff v).re
  refine Integrable.mono' (hu.add hv) (entry_continuous V seed hseed u v).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  exact dens_entry_le_add (seed ξ).density u v

/-! ### A measure is determined by uniform approximations of its density -/

/-- Let `ν` be a measure with `ν B = p B` on measurable sets, and `t ≥ 0` a function such that for every `η > 0`
there is an integrable `g` with `|t − g| ≤ η` everywhere and `|p B − ∫_B g| ≤ η` for all measurable `B`. If `μ` is
`σ`-finite then `ν` has the density `t` with respect to `μ`. -/
private lemma measure_eq_withDensity_of_uniform {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [SigmaFinite μ] (t : Ω → ℝ) (ht0 : ∀ x, 0 ≤ t x) (p : Set Ω → ℝ)
    (hν : ∀ B, MeasurableSet B → ν B = ENNReal.ofReal (p B))
    (happ : ∀ η : ℝ, 0 < η → ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ x, |t x - g x| ≤ η) ∧
      ∀ B, MeasurableSet B → |p B - ∫ x in B, g x ∂μ| ≤ η) :
    ν = μ.withDensity (fun x => ENNReal.ofReal (t x)) := by
  -- `t` is a pointwise limit of integrable functions
  have htm : AEStronglyMeasurable t μ := by
    choose g hg using fun k : ℕ => happ (1 / ((k : ℝ) + 1)) (by positivity)
    refine aestronglyMeasurable_of_tendsto_ae (u := Filter.atTop) (f := g)
      (fun k => (hg k).1.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq, abs_sub_comm]
    exact (hg k).2.1 x
  -- on sets of finite measure `t` is integrable with integral `p B`
  have hfin : ∀ B, MeasurableSet B → μ B < ∞ → IntegrableOn t B μ ∧ ∫ x in B, t x ∂μ = p B := by
    intro B hB hBfin
    have hint : IntegrableOn t B μ := by
      obtain ⟨g, hg, hgt, -⟩ := happ 1 one_pos
      have h1 : IntegrableOn (fun x => t x - g x) B μ :=
        Measure.integrableOn_of_bounded hBfin.ne (htm.sub hg.aestronglyMeasurable) (M := 1)
          (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgt x)
      have h2 := h1.add hg.integrableOn
      have e : (fun x => t x - g x) + g = t := by
        funext x
        simp
      rwa [e] at h2
    refine ⟨hint, ?_⟩
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    have hm : 0 ≤ μ.real B := measureReal_nonneg
    obtain ⟨g, hg, hgt, hgp⟩ := happ (ε / (1 + μ.real B)) (by positivity)
    have h3 : |∫ x in B, t x ∂μ - ∫ x in B, g x ∂μ| ≤ ε / (1 + μ.real B) * μ.real B := by
      rw [← integral_sub hint hg.integrableOn]
      have h4 := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := B) (f := fun x => t x - g x)
        (C := ε / (1 + μ.real B)) hBfin (fun x _ => by rw [Real.norm_eq_abs]; exact hgt x)
      rwa [Real.norm_eq_abs] at h4
    have h5 := hgp B hB
    calc |∫ x in B, t x ∂μ - p B|
        ≤ |∫ x in B, t x ∂μ - ∫ x in B, g x ∂μ| + |∫ x in B, g x ∂μ - p B| := abs_sub_le _ _ _
      _ ≤ ε / (1 + μ.real B) * μ.real B + ε / (1 + μ.real B) :=
          add_le_add h3 (by rw [abs_sub_comm]; exact h5)
      _ = ε := by
          field_simp
          ring
  -- hence the two measures agree on measurable sets of finite `μ`-measure
  have hfin2 : ∀ B, MeasurableSet B → μ B < ∞ →
      ν B = μ.withDensity (fun x => ENNReal.ofReal (t x)) B := by
    intro B hB hBfin
    obtain ⟨hint, hval⟩ := hfin B hB hBfin
    rw [hν B hB, withDensity_apply _ hB, ← hval,
      ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall ht0)]
  -- and `μ` is `σ`-finite
  rw [Measure.ext_iff_of_iUnion_eq_univ (iUnion_spanningSets μ)]
  intro i
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  exact hfin2 _ (hB.inter (measurableSet_spanningSets μ i))
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top μ i))

/-! ### Truncated Born sums of the effects -/

/-- For a finite set `F` of Fock indices, the truncated Born sum of the effect `P(B)` against any array `X` is the
integral over `B` of the truncated overlaps `(2π)⁻ⁿ ∑_{i,j ∈ F} ρ(ξ,V)_{ij} X_{ji}`. -/
private lemma trunc_born {n : ℕ}
    (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (heff : ∀ B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet B → ∀ u v : Occupation (Fin n),
      P.effect B u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ in B, (seed ξ).coefficients u v)
    (hint : ∀ u v : Occupation (Fin n), Integrable (fun ξ => (seed ξ).coefficients u v) volume)
    (X : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))) (hB : MeasurableSet B)
    (F : Finset (Occupation (Fin n))) :
    Integrable (fun ξ => 1 / (2 * Real.pi) ^ n *
      (∑ i ∈ F, ∑ j ∈ F, (seed ξ).coefficients i j * X j i).re) volume ∧
    (∑ i ∈ F, ∑ j ∈ F, P.effect B i j * X j i).re =
      ∫ ξ in B, 1 / (2 * Real.pi) ^ n * (∑ i ∈ F, ∑ j ∈ F, (seed ξ).coefficients i j * X j i).re := by
  have hS : Integrable (fun ξ => ∑ i ∈ F, ∑ j ∈ F, (seed ξ).coefficients i j * X j i) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).mul_const _
  refine ⟨hS.re.const_mul _, ?_⟩
  have h1 : ∑ i ∈ F, ∑ j ∈ F, P.effect B i j * X j i =
      ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) *
        ∫ ξ in B, ∑ i ∈ F, ∑ j ∈ F, (seed ξ).coefficients i j * X j i := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      ((hint i j).mul_const _).integrableOn), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => ((hint i j).mul_const _).integrableOn), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, heff B hB i j, mul_assoc]
  rw [h1, Complex.re_ofReal_mul, integral_const_mul]
  congr 1
  exact (integral_re hS.integrableOn).symm

/-! ### The statement -/

private theorem physical_born {n : ℕ}
    (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (seed : EuclideanSpace ℝ (Fin n ⊕ Fin n) → State (Occupation (Fin n)))
    (hseed : ∀ ξ, IsGaussianState (seed ξ) (WithLp.ofLp ξ) V)
    (heff : ∀ B : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet B → ∀ u v : Occupation (Fin n),
      P.effect B u v = ((1 / (2 * Real.pi) ^ n : ℝ) : ℂ) * ∫ ξ in B, (seed ξ).coefficients u v)
    (ρ : State (Occupation (Fin n))) :
    P.law ρ.coefficients =
      (volume : Measure (EuclideanSpace ℝ (Fin n ⊕ Fin n))).withDensity (fun ξ =>
        ENNReal.ofReal (1 / (2 * Real.pi) ^ n *
          (∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n),
            (seed ξ).coefficients u v * ρ.coefficients v u).re)) := by
  have hcpos : (0 : ℝ) < 1 / (2 * Real.pi) ^ n := by positivity
  have hint := entry_integrable P V seed hseed heff
  obtain ⟨hb1, -, hb3⟩ := born_truncation ρ.coefficients ρ.density
  refine measure_eq_withDensity_of_uniform volume (P.law ρ.coefficients)
    (fun ξ => 1 / (2 * Real.pi) ^ n *
      (∑' u : Occupation (Fin n), ∑' v : Occupation (Fin n),
        (seed ξ).coefficients u v * ρ.coefficients v u).re)
    (fun ξ => mul_nonneg hcpos.le (hb3 _ (dens_effB (seed ξ).density)).2)
    (fun B => (∑' i : Occupation (Fin n), ∑' j : Occupation (Fin n),
      P.effect B i j * ρ.coefficients j i).re)
    (fun B hB => P.law_born ρ.coefficients ρ.density B hB) ?_
  intro η hη
  have hc1 : (0 : ℝ) < 1 / (2 * Real.pi) ^ n + 1 := by linarith
  obtain ⟨F₀, hF₀⟩ := hb1 (η / (1 / (2 * Real.pi) ^ n + 1)) (div_pos hη hc1)
  have hη' : η / (1 / (2 * Real.pi) ^ n + 1) ≤ η := div_le_self hη.le (by linarith)
  have hcη : 1 / (2 * Real.pi) ^ n * (η / (1 / (2 * Real.pi) ^ n + 1)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hc1]
    nlinarith
  refine ⟨fun ξ => 1 / (2 * Real.pi) ^ n *
      (∑ i ∈ F₀, ∑ j ∈ F₀, (seed ξ).coefficients i j * ρ.coefficients j i).re,
    (trunc_born P seed heff hint ρ.coefficients Set.univ MeasurableSet.univ F₀).1,
    fun ξ => ?_, fun B hB => ?_⟩
  · have h1 := hF₀ F₀ subset_rfl _ (dens_effB (seed ξ).density)
    rw [← mul_sub, abs_mul, abs_of_pos hcpos, ← Complex.sub_re]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h1) hcpos.le).trans hcη
  · have h1 := hF₀ F₀ subset_rfl _ (P.effect_form B hB)
    rw [← (trunc_born P seed heff hint ρ.coefficients B hB F₀).2, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (h1.trans hη')

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

/-- `1/(2π)ⁿ · 1/√d = 1/√((2π)^{2n} d)` for `d > 0`. -/
private lemma norm_const (n : ℕ) (d : ℝ) (hd : 0 < d) :
    1 / (2 * Real.pi) ^ n * (1 / Real.sqrt d) =
      1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card (Fin n ⊕ Fin n) * d) := by
  have hpos : (0 : ℝ) ≤ (2 * Real.pi) ^ n := by positivity
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by
    simp [Fintype.card_sum, two_mul]
  rw [hcard, mul_comm 2 n, pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos]
  field_simp

theorem solution {n : ℕ}
    (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (V : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hP : IsGaussianMeasurement P V)
    (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hρ : IsGaussianState ρ μ S) :
    P.law ρ.coefficients = multivariateGaussian (WithLp.toLp 2 μ) (S + V) := by
  obtain ⟨seed, hseed, heff⟩ := hP
  -- the covariance matrices are positive definite
  obtain ⟨hV, hS, -, -, -⟩ := gaussian_overlap (seed 0) ρ _ μ V S (hseed 0) hρ
  have hSV : (S + V).PosDef := hS.add hV
  have hdet : 0 < (S + V).det := hSV.det_pos
  -- the outcome density is `(2π)⁻ⁿ Tr(seed(ξ) ρ)`, and the overlap of two Gaussian states is explicit
  rw [physical_born P V seed hseed heff ρ, multivariateGaussian_density _ _ hSV]
  congr 1
  funext ξ
  congr 1
  have hov := (gaussian_overlap (seed ξ) ρ _ μ V S (hseed ξ) hρ).2.2.2.2
  rw [hov, Complex.ofReal_re, add_comm V S, ← mul_assoc, norm_const n _ hdet]
