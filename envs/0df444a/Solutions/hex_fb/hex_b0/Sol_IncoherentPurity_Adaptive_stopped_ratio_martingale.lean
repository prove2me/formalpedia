-- Prove2me | solution 1 for IncoherentPurity.Adaptive.stopped_ratio_martingale
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:45.802811+00:00
-- url     : https://prove2.me/submissions/ffb1c492-236c-4a9b-bdf7-5b65df243bd8

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive

/-- The stopped product `Ψ₀ = 1`, `Ψ_{t+1} = Ψ_t (1 + η_t)`. -/
def aux_srm_psi {X : Type*} (η : ℕ → X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 1
  | t + 1 => fun x => aux_srm_psi η t x * (1 + η t x)

theorem aux_srm_int {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ (fun x => by
    rw [Real.norm_eq_abs]; exact hC x))

/-- Centering kills bounded measurable multipliers. -/
theorem aux_srm_L1 {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsFiniteMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ mX) (Z g : X → ℝ) (hZ : Measurable[m] Z) (C : ℝ)
    (hZb : ∀ x, |Z x| ≤ C) (hg : Integrable g μ) (hmean : μ[g | m] =ᵐ[μ] 0) :
    ∫ x, Z x * g x ∂μ = 0 := by
  have h := condExp_stronglyMeasurable_mul_of_bound hm hZ.stronglyMeasurable hg C
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hZb x))
  change ∫ x, (Z * g) x ∂μ = 0
  rw [← integral_condExp hm]
  have h2 : μ[Z * g | m] =ᵐ[μ] 0 := by
    filter_upwards [h, hmean] with x hx1 hx2
    rw [hx1, Pi.mul_apply, hx2]; simp
  rw [integral_congr_ae h2]; simp

/-- Conditional variance bound with a nonnegative bounded measurable multiplier. -/
theorem aux_srm_L2 {X : Type*} {mX : MeasurableSpace X} {μ : Measure X} [IsFiniteMeasure μ]
    {m : MeasurableSpace X} (hm : m ≤ mX) (Z g : X → ℝ) (hZ : Measurable[m] Z) (C : ℝ)
    (hZb : ∀ x, |Z x| ≤ C) (hZ0 : ∀ x, 0 ≤ Z x) (hg : Integrable g μ) (s : ℝ)
    (hvar : μ[g | m] ≤ᵐ[μ] fun _ => s) :
    ∫ x, Z x * g x ∂μ ≤ s * ∫ x, Z x ∂μ := by
  have h := condExp_stronglyMeasurable_mul_of_bound hm hZ.stronglyMeasurable hg C
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact hZb x))
  have hZmX : Measurable[mX] Z := hZ.mono hm le_rfl
  have hZint : Integrable Z μ := aux_srm_int hZmX C hZb
  change ∫ x, (Z * g) x ∂μ ≤ _
  rw [← integral_condExp hm, integral_congr_ae h]
  have hint1 : Integrable (Z * μ[g | m]) μ := integrable_condExp.congr h
  rw [← integral_const_mul]
  refine integral_mono_ae hint1 (hZint.const_mul s) ?_
  filter_upwards [hvar] with x hx
  simp only [Pi.mul_apply]
  rw [mul_comm s]
  exact mul_le_mul_of_nonneg_left hx (hZ0 x)

theorem aux_srm_mul_int {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    [IsFiniteMeasure μ] {Z g : X → ℝ} (hZ : Measurable Z) (hg : Measurable g) (C : ℝ)
    (hZb : ∀ x, |Z x| ≤ C) (hgb : ∀ x, |g x| ≤ 1) : Integrable (fun x => Z x * g x) μ := by
  refine aux_srm_int (hZ.mul hg) C (fun x => ?_)
  rw [abs_mul]
  calc |Z x| * |g x| ≤ |Z x| * 1 := mul_le_mul_of_nonneg_left (hgb x) (abs_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hZb x

theorem aux_srm_int3 {X : Type*} {mX : MeasurableSpace X} {μ : Measure X}
    {A B C : X → ℝ} (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) :
    ∫ x, (A x + 2 * B x + C x) ∂μ = ∫ x, A x ∂μ + 2 * ∫ x, B x ∂μ + ∫ x, C x ∂μ := by
  rw [integral_add (show Integrable (fun x => A x + 2 * B x) μ from hA.add (hB.const_mul 2)) hC,
    integral_add hA (show Integrable (fun x => 2 * B x) μ from hB.const_mul 2), integral_const_mul]

set_option linter.unusedVariables false in
theorem solution {X : Type*} {mX : MeasurableSpace X} (μ : Measure X)
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace X) (hF : ∀ t, F t ≤ mX) (hmono : Monotone F)
    (N : ℕ) (Φ ξ : ℕ → X → ℝ) (G : ℕ → Set X) (s r : ℝ) (hs : 0 ≤ s) (hr : 0 < r)
    (hΦ0 : ∀ x, Φ 0 x = 1)
    (hΦm : ∀ t, Measurable[F t] (Φ t)) (hξm : ∀ t, Measurable[F (t + 1)] (ξ t))
    (hGm : ∀ t, MeasurableSet[F t] (G t)) (hGanti : ∀ t, G (t + 1) ⊆ G t)
    (hstep : ∀ t, t < N → ∀ x ∈ G t, Φ (t + 1) x = Φ t x * (1 + ξ t x))
    (hbdd : ∀ t, t < N → ∀ x ∈ G t, |ξ t x| ≤ 1)
    (hmean : ∀ t, t < N → condExp (F t) μ ((G t).indicator (ξ t)) =ᵐ[μ] 0)
    (hvar : ∀ t, t < N → condExp (F t) μ ((G t).indicator (fun x => ξ t x ^ 2)) ≤ᵐ[μ] fun _ => s) :
  μ (G N ∩ {x | r < |Φ N x - 1|}) ≤
    ENNReal.ofReal ((N : ℝ) * s * (1 + s) ^ N / r ^ 2) := by
  set η : ℕ → X → ℝ := fun t => (G t).indicator (ξ t) with hηdef
  set Ψ := aux_srm_psi η with hΨdef
  have hΨ0 : ∀ x, Ψ 0 x = 1 := fun x => rfl
  have hΨs : ∀ t x, Ψ (t + 1) x = Ψ t x * (1 + η t x) := fun t x => rfl
  -- measurability
  have hηm : ∀ t, Measurable[F (t + 1)] (η t) := fun t =>
    (hξm t).indicator ((hmono (Nat.le_succ t)) _ (hGm t))
  have hηmX : ∀ t, Measurable (η t) := fun t => (hηm t).mono (hF _) le_rfl
  have hΨm : ∀ t, Measurable[F t] (Ψ t) := by
    intro t
    induction t with
    | zero => exact measurable_const
    | succ t ih =>
      have : Ψ (t + 1) = fun x => Ψ t x * (1 + η t x) := funext (hΨs t)
      rw [this]
      exact (ih.mono (hmono (Nat.le_succ t)) le_rfl).mul (measurable_const.add (hηm t))
  have hΨmX : ∀ t, Measurable (Ψ t) := fun t => (hΨm t).mono (hF _) le_rfl
  -- bounds
  have hηb : ∀ t, t < N → ∀ x, |η t x| ≤ 1 := by
    intro t ht x
    by_cases hx : x ∈ G t
    · simp only [hηdef, Set.indicator_of_mem hx]; exact hbdd t ht x hx
    · simp [hηdef, Set.indicator_of_notMem hx]
  have hΨb : ∀ t, t ≤ N → ∀ x, |Ψ t x| ≤ 2 ^ t := by
    intro t
    induction t with
    | zero => intro _ x; simp [hΨ0]
    | succ t ih =>
      intro ht x
      rw [hΨs, abs_mul, pow_succ]
      have h1 := ih (by omega) x
      have h2 : |1 + η t x| ≤ 2 := by
        have := hηb t (by omega) x
        calc |1 + η t x| ≤ |1| + |η t x| := abs_add_le _ _
          _ ≤ 2 := by norm_num; linarith
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hηint : ∀ t, t < N → Integrable (η t) μ := fun t ht => aux_srm_int (hηmX t) 1 (hηb t ht)
  have hη2int : ∀ t, t < N → Integrable (fun x => η t x ^ 2) μ := by
    intro t ht
    refine aux_srm_int ((hηmX t).pow_const 2) 1 (fun x => ?_)
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hηb t ht x)
  have hη2var : ∀ t, t < N → μ[fun x => η t x ^ 2 | F t] ≤ᵐ[μ] fun _ => s := by
    intro t ht
    have : (fun x => η t x ^ 2) = (G t).indicator (fun x => ξ t x ^ 2) := by
      funext x
      by_cases hx : x ∈ G t
      · simp [hηdef, Set.indicator_of_mem hx]
      · simp [hηdef, Set.indicator_of_notMem hx]
    rw [this]; exact hvar t ht
  -- integrability of the processes
  have hP2int : ∀ t, t ≤ N → Integrable (fun x => Ψ t x ^ 2) μ := by
    intro t ht
    refine aux_srm_int ((hΨmX t).pow_const 2) ((2 ^ t) ^ 2) (fun x => ?_)
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hΨb t ht x) 2
  have hQ2int : ∀ t, t ≤ N → Integrable (fun x => (Ψ t x - 1) ^ 2) μ := by
    intro t ht
    refine aux_srm_int (((hΨmX t).sub measurable_const).pow_const 2) ((2 ^ t + 1) ^ 2)
      (fun x => ?_)
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    calc |Ψ t x - 1| ≤ |Ψ t x| + |1| := abs_sub _ _
      _ ≤ 2 ^ t + 1 := by have := hΨb t ht x; simp; linarith
  have hη2b : ∀ t, t < N → ∀ x, |η t x ^ 2| ≤ 1 := by
    intro t ht x
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hηb t ht x)
  -- one-step moment recursions
  have hstepP : ∀ t, t < N → ∫ x, Ψ (t + 1) x ^ 2 ∂μ ≤ (1 + s) * ∫ x, Ψ t x ^ 2 ∂μ := by
    intro t ht
    have hZb : ∀ x, |Ψ t x ^ 2| ≤ (2 ^ t) ^ 2 := by
      intro x; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hΨb t ht.le x) 2
    have e : ∀ x, Ψ (t + 1) x ^ 2 =
        Ψ t x ^ 2 + 2 * (Ψ t x ^ 2 * η t x) + Ψ t x ^ 2 * η t x ^ 2 := by
      intro x; rw [hΨs]; ring
    simp_rw [e]
    rw [aux_srm_int3 (hP2int t ht.le)
      (aux_srm_mul_int ((hΨmX t).pow_const 2) (hηmX t) _ hZb (hηb t ht))
      (aux_srm_mul_int ((hΨmX t).pow_const 2) ((hηmX t).pow_const 2) _ hZb (hη2b t ht))]
    have h1 := aux_srm_L1 (hF t) (fun x => Ψ t x ^ 2) (η t) ((hΨm t).pow_const 2) _ hZb
      (hηint t ht) (hmean t ht)
    have h2 := aux_srm_L2 (hF t) (fun x => Ψ t x ^ 2) (fun x => η t x ^ 2)
      ((hΨm t).pow_const 2) _ hZb (fun x => sq_nonneg _) (hη2int t ht) s (hη2var t ht)
    rw [h1]; linarith
  have hstepQ : ∀ t, t < N → ∫ x, (Ψ (t + 1) x - 1) ^ 2 ∂μ ≤
      ∫ x, (Ψ t x - 1) ^ 2 ∂μ + s * ∫ x, Ψ t x ^ 2 ∂μ := by
    intro t ht
    have hZb : ∀ x, |Ψ t x ^ 2| ≤ (2 ^ t) ^ 2 := by
      intro x; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hΨb t ht.le x) 2
    have hWb : ∀ x, |(Ψ t x - 1) * Ψ t x| ≤ (2 ^ t + 1) * 2 ^ t := by
      intro x
      rw [abs_mul]
      have h0 := hΨb t ht.le x
      have : |Ψ t x - 1| ≤ 2 ^ t + 1 := by
        calc |Ψ t x - 1| ≤ |Ψ t x| + |1| := abs_sub _ _
          _ ≤ 2 ^ t + 1 := by simp; linarith
      exact mul_le_mul this h0 (abs_nonneg _) (by positivity)
    have hWm : Measurable[F t] (fun x => (Ψ t x - 1) * Ψ t x) :=
      ((hΨm t).sub measurable_const).mul (hΨm t)
    have e : ∀ x, (Ψ (t + 1) x - 1) ^ 2 =
        (Ψ t x - 1) ^ 2 + 2 * ((Ψ t x - 1) * Ψ t x * η t x) + Ψ t x ^ 2 * η t x ^ 2 := by
      intro x; rw [hΨs]; ring
    simp_rw [e]
    rw [aux_srm_int3 (hQ2int t ht.le)
      (aux_srm_mul_int (hWm.mono (hF t) le_rfl) (hηmX t) _ hWb (hηb t ht))
      (aux_srm_mul_int ((hΨmX t).pow_const 2) ((hηmX t).pow_const 2) _ hZb (hη2b t ht))]
    have h1 := aux_srm_L1 (hF t) (fun x => (Ψ t x - 1) * Ψ t x) (η t) hWm _ hWb
      (hηint t ht) (hmean t ht)
    have h2 := aux_srm_L2 (hF t) (fun x => Ψ t x ^ 2) (fun x => η t x ^ 2)
      ((hΨm t).pow_const 2) _ hZb (fun x => sq_nonneg _) (hη2int t ht) s (hη2var t ht)
    rw [h1]; linarith
  have hP : ∀ t, t ≤ N → ∫ x, Ψ t x ^ 2 ∂μ ≤ (1 + s) ^ t := by
    intro t
    induction t with
    | zero => intro _; simp [hΨ0]
    | succ t ih =>
      intro ht
      have := hstepP t (by omega)
      rw [pow_succ]
      nlinarith [ih (by omega)]
  have hQ : ∀ t, t ≤ N → ∫ x, (Ψ t x - 1) ^ 2 ∂μ ≤ t * s * (1 + s) ^ t := by
    intro t
    induction t with
    | zero => intro _; simp [hΨ0]
    | succ t ih =>
      intro ht
      have h1 := hstepQ t (by omega)
      have h2 := ih (by omega)
      have h3 := hP t (by omega)
      have h4 : (1 : ℝ) ≤ 1 + s := by linarith
      have hp : (0 : ℝ) ≤ (1 + s) ^ t := by positivity
      have h5 : (t : ℝ) * s * (1 + s) ^ t + s * (1 + s) ^ t ≤ (t + 1) * s * (1 + s) ^ (t + 1) := by
        rw [pow_succ]
        have : 0 ≤ (t + 1 : ℝ) * s * (1 + s) ^ t := by positivity
        nlinarith
      push_cast
      nlinarith
  -- Ψ agrees with Φ on the good events
  have hagree : ∀ t, t ≤ N → ∀ x ∈ G t, Ψ t x = Φ t x := by
    intro t
    induction t with
    | zero => intro _ x _; rw [hΨ0, hΦ0]
    | succ t ih =>
      intro ht x hx
      have hxt : x ∈ G t := hGanti t hx
      rw [hΨs, ih (by omega) x hxt, hstep t (by omega) x hxt]
      simp [hηdef, Set.indicator_of_mem hxt]
  -- Chebyshev
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have hsub : G N ∩ {x | r < |Φ N x - 1|} ⊆
      {x | ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal ((Ψ N x - 1) ^ 2)} := by
    intro x hx
    obtain ⟨hxG, hxr⟩ := hx
    simp only [Set.mem_ofPred_eq] at hxr ⊢
    rw [hagree N le_rfl x hxG]
    apply ENNReal.ofReal_le_ofReal
    have := mul_self_lt_mul_self hr.le hxr
    rw [pow_two, pow_two, ← abs_mul_abs_self (Φ N x - 1)]
    exact this.le
  have hmeas : Measurable (fun x => ENNReal.ofReal ((Ψ N x - 1) ^ 2)) :=
    (((hΨmX N).sub measurable_const).pow_const 2).ennreal_ofReal
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) hmeas.aemeasurable (ENNReal.ofReal (r ^ 2))
  rw [← ofReal_integral_eq_lintegral_ofReal (hQ2int N le_rfl)
    (ae_of_all _ (fun x => sq_nonneg _))] at hmk
  have h1 := (mul_le_mul_right (measure_mono hsub) (ENNReal.ofReal (r ^ 2))).trans
    (hmk.trans (ENNReal.ofReal_le_ofReal (hQ N le_rfl)))
  have hne : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hr2).ne'
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_div_of_pos hr2] at h1
  exact h1
