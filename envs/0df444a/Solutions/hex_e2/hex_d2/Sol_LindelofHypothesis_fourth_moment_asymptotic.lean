-- Prove2me | solution 1 for LindelofHypothesis.fourth_moment_asymptotic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T16:51:43.665122+00:00
-- url     : https://prove2.me/submissions/6ecf9005-7154-4df8-b3d3-a2b5f0ff69d7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_e4.hex_50.Thm_ZetaFourthMoment_smoothed_fourth_moment
import Theorems.hex_1a.hex_5b.Thm_GuthMaynard_integral_norm_riemannZeta_half_pow_four_le

-- vendored from Solutions.Lib.FourthMoment
section Solutions_Lib_FourthMoment

/-!
Shared definitions for the fourth moment of ζ (Lindelöf milestone 17).

Approximate functional equation (AFE) for `|ζ(1/2+it)|⁴`, with `G(s) = e^{s²}`:

* `gRatio t s = (Γ_ℝ(1/2+s+it) Γ_ℝ(1/2+s−it) / (Γ_ℝ(1/2+it) Γ_ℝ(1/2−it)))²`;
* `Vafe t x = (1/2πi) ∫_{(1)} e^{s²} gRatio t s x^{-s} ds/s`, parametrised by `s = 1 + iy`;
* `afeTerm t (a, b) = d(a) d(b) (ab)^{-1/2} (b/a)^{it} Vafe t (ab)` for `a, b ≥ 1`, else `0`.

The AFE (`Theorems/Local_M17_afe.lean`) says `|ζ(1/2+it)|⁴ = 2 Σ_{a,b} afeTerm t (a,b) + O(e^{-t})`.
-/

open Complex

namespace P2mLib.FourthMoment

/-- The squared ratio of archimedean factors in the AFE for `|ζ(1/2+it)|⁴`. -/
noncomputable def gRatio (t : ℝ) (s : ℂ) : ℂ :=
  (Gammaℝ (1 / 2 + s + t * I) * Gammaℝ (1 / 2 + s - t * I) /
    (Gammaℝ (1 / 2 + t * I) * Gammaℝ (1 / 2 - t * I))) ^ 2

/-- The AFE weight `V_t(x) = (1/2πi) ∫_{(1)} e^{s²} gRatio t s x^{-s} ds/s`, with `s = 1 + iy`. -/
noncomputable def Vafe (t x : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ y : ℝ, cexp ((1 + y * I) ^ 2) * gRatio t (1 + y * I) *
    (x : ℂ) ^ (-(1 + y * I)) / (1 + y * I)

/-- The AFE term `d(a) d(b) (ab)^{-1/2} (b/a)^{it} V_t(ab)` (zero if `a = 0` or `b = 0`). -/
noncomputable def afeTerm (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) /
      (Real.sqrt ((p.1 : ℝ) * p.2) : ℂ) * ((p.2 : ℂ) / p.1) ^ ((t : ℂ) * I) *
      Vafe t ((p.1 : ℝ) * p.2)

/-- The smooth plateau weight: `0` outside `[α, β]`, `1` on `[α + Δ, β − Δ]`. -/
noncomputable def plateau (α β Δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - α) / Δ) * Real.smoothTransition ((β - t) / Δ)

end P2mLib.FourthMoment

end Solutions_Lib_FourthMoment

/-!
Milestone 17 reduction: the smoothed fourth moment of `ζ(1/2+it)` implies the sharp
asymptotic `∫_0^T |ζ(1/2+it)|⁴ dt = T P(log T) + o(T)` with `deg P ≤ 4`.
-/

open Complex Filter Asymptotics P2mLib.FourthMoment

namespace M17Red

/-- `|ζ(1/2+it)|⁴` is continuous in `t` (the line `Re s = 1/2` avoids the pole). -/
lemma continuous_zeta4 : Continuous fun t : ℝ => ‖riemannZeta (1 / 2 + t * I)‖ ^ 4 := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hc : ContinuousAt (fun t : ℝ => riemannZeta (1 / 2 + t * I)) t :=
    ContinuousAt.comp (f := fun t : ℝ => (1 / 2 + (t : ℂ) * I))
      (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
  exact hc.norm.pow 4

lemma plateau_nonneg (α β Δ t : ℝ) : 0 ≤ plateau α β Δ t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma plateau_le_one (α β Δ t : ℝ) : plateau α β Δ t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

lemma plateau_eq_one {α β Δ t : ℝ} (hΔ : 0 < Δ) (h1 : α + Δ ≤ t) (h2 : t ≤ β - Δ) :
    plateau α β Δ t = 1 := by
  unfold plateau
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ hΔ]; linarith
  · rw [le_div_iff₀ hΔ]; linarith

lemma continuous_plateau (α β Δ : ℝ) : Continuous (plateau α β Δ) := by
  unfold plateau
  have := Real.smoothTransition.continuous
  fun_prop

/-- `P = Q − Q' + Q'' − Q''' + Q''''`; for `deg Q ≤ 4` it solves `P + P' = Q`,
so `t P(log t)` is an antiderivative of `Q(log t)`. -/
noncomputable def antiP (Q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range 5, (-1 : ℝ) ^ k • Polynomial.derivative^[k] Q

lemma antiP_add_derivative (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ 4) :
    antiP Q + Polynomial.derivative (antiP Q) = Q := by
  have h5 : Polynomial.derivative^[5] Q = 0 := Polynomial.iterate_derivative_eq_zero (by omega)
  simp only [antiP, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, map_smul,
    ← Function.iterate_succ_apply' Polynomial.derivative]
  rw [h5]
  simp only [Function.iterate_zero, id, Function.iterate_one]
  module

lemma antiP_natDegree (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ 4) : (antiP Q).natDegree ≤ 4 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  exact (Polynomial.natDegree_iterate_derivative Q k).trans (by omega)

lemma hasDerivAt_antiP (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ 4) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t => t * (antiP Q).eval (Real.log t)) (Q.eval (Real.log t)) t := by
  have h1 := ((antiP Q).hasDerivAt (Real.log t)).comp t (Real.hasDerivAt_log ht)
  have h2 : HasDerivAt (fun t => t * (antiP Q).eval (Real.log t))
      (1 * (antiP Q).eval (Real.log t) +
        t * ((Polynomial.derivative (antiP Q)).eval (Real.log t) * t⁻¹)) t :=
    (hasDerivAt_id' t).mul h1
  refine h2.congr_deriv ?_
  have := congrArg (Polynomial.eval (Real.log t)) (antiP_add_derivative Q hQ)
  simp only [Polynomial.eval_add] at this
  rw [← this, one_mul, ← mul_assoc, mul_comm t, mul_assoc, mul_inv_cancel₀ ht, mul_one]

lemma continuousOn_eval_log (Q : Polynomial ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t => Q.eval (Real.log t)) (Set.Icc a b) :=
  Q.continuous.comp_continuousOn
    (Real.continuousOn_log.mono fun _ hx => (ha.trans_le hx.1).ne')

lemma integral_eval_log (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ 4) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∫ t in a..b, Q.eval (Real.log t) =
      b * (antiP Q).eval (Real.log b) - a * (antiP Q).eval (Real.log a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t * (antiP Q).eval (Real.log t)) (fun x hx => ?_)
    ((continuousOn_eval_log Q ha).intervalIntegrable_of_Icc hab)
  rw [Set.uIcc_of_le hab] at hx
  exact hasDerivAt_antiP Q hQ (ha.trans_le hx.1).ne'

/-- `|Q(x)| ≤ M Λ⁴` for `1 ≤ x ≤ Λ`, with `M = Σ |coeff|`, when `deg Q ≤ 4`. -/
lemma abs_eval_le (Q : Polynomial ℝ) (hQ : Q.natDegree ≤ 4) {x Λ : ℝ} (hx : 1 ≤ x)
    (hxΛ : x ≤ Λ) : |Q.eval x| ≤ (∑ i ∈ Finset.range 5, |Q.coeff i|) * Λ ^ 4 := by
  rw [Polynomial.eval_eq_sum_range' (n := 5) (by omega), Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (by linarith : (0 : ℝ) < x)]
  have hi : i ≤ 4 := by simp at hi; omega
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc x ^ i ≤ x ^ 4 := pow_le_pow_right₀ hx hi
    _ ≤ Λ ^ 4 := by gcongr

/-- Replacing the plateau weight by `1` costs at most the two ramps of length `Δ`. -/
lemma integral_mul_plateau_sub {g : ℝ → ℝ} {α β Δ M : ℝ} (hΔ : 0 < Δ) (hαβ : α + 2 * Δ ≤ β)
    (hg : ContinuousOn g (Set.Icc α β)) (hM : ∀ t ∈ Set.Icc α β, |g t| ≤ M) :
    |(∫ t in α..β, g t * plateau α β Δ t) - ∫ t in α..β, g t| ≤ 2 * Δ * M := by
  have hαβ' : α ≤ β := by linarith
  have hgw : ContinuousOn (fun t => g t * plateau α β Δ t) (Set.Icc α β) :=
    hg.mul (continuous_plateau α β Δ).continuousOn
  have hint : ∀ a b, a ∈ Set.Icc α β → b ∈ Set.Icc α β →
      IntervalIntegrable (fun t => g t * plateau α β Δ t - g t) MeasureTheory.volume a b :=
    fun a b ha hb => ((hgw.sub hg).mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hm1 : α ≤ α + Δ := by linarith
  have hm2 : α + Δ ≤ β - Δ := by linarith
  have hm3 : β - Δ ≤ β := by linarith
  have mα : α ∈ Set.Icc α β := ⟨le_rfl, hαβ'⟩
  have mβ : β ∈ Set.Icc α β := ⟨hαβ', le_rfl⟩
  have m1 : α + Δ ∈ Set.Icc α β := ⟨hm1, by linarith⟩
  have m2 : β - Δ ∈ Set.Icc α β := ⟨by linarith, hm3⟩
  rw [← intervalIntegral.integral_sub (hgw.intervalIntegrable_of_Icc hαβ')
      (hg.intervalIntegrable_of_Icc hαβ'),
    ← intervalIntegral.integral_add_adjacent_intervals (b := α + Δ) (hint _ _ mα m1)
      (hint _ _ m1 mβ),
    ← intervalIntegral.integral_add_adjacent_intervals (a := α + Δ) (b := β - Δ)
      (hint _ _ m1 m2) (hint _ _ m2 mβ)]
  have hmid : ∫ t in (α + Δ)..(β - Δ), (g t * plateau α β Δ t - g t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    intro t ht
    rw [Set.uIcc_of_le hm2] at ht
    simp [plateau_eq_one hΔ ht.1 ht.2]
  rw [hmid, zero_add]
  have hpt : ∀ t ∈ Set.Icc α β, ‖g t * plateau α β Δ t - g t‖ ≤ M := by
    intro t ht
    rw [Real.norm_eq_abs, show g t * plateau α β Δ t - g t = g t * (plateau α β Δ t - 1) by ring,
      abs_mul]
    have : |plateau α β Δ t - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [plateau_nonneg α β Δ t, plateau_le_one α β Δ t]
    calc |g t| * |plateau α β Δ t - 1| ≤ M * 1 :=
          mul_le_mul (hM t ht) this (abs_nonneg _) ((abs_nonneg _).trans (hM t ht))
      _ = M := mul_one M
  have e1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := α) (b := α + Δ)
    (f := fun t => g t * plateau α β Δ t - g t) (C := M) (fun x hx => hpt x (by
      rw [Set.uIoc_of_le hm1] at hx; exact ⟨hx.1.le, by linarith [hx.2]⟩))
  have e2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := β - Δ) (b := β)
    (f := fun t => g t * plateau α β Δ t - g t) (C := M) (fun x hx => hpt x (by
      rw [Set.uIoc_of_le hm3] at hx; exact ⟨by linarith [hx.1], hx.2⟩))
  rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hΔ] at e1
  rw [Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hΔ] at e2
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ M * Δ + M * Δ := add_le_add e1 e2
    _ = 2 * Δ * M := by ring

/-- Lower bound: the plateau on `[α, T]` sits below the indicator of `[0, T]`. -/
lemma integral_plateau_le {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {α T Δ : ℝ}
    (hα : 0 ≤ α) (hαT : α ≤ T) :
    ∫ t in α..T, f t * plateau α T Δ t ≤ ∫ t in (0 : ℝ)..T, f t := by
  calc ∫ t in α..T, f t * plateau α T Δ t ≤ ∫ t in α..T, f t := by
        apply intervalIntegral.integral_mono_on hαT
        · exact (hf.mul (continuous_plateau _ _ _)).intervalIntegrable _ _
        · exact hf.intervalIntegrable _ _
        · intro t _; exact mul_le_of_le_one_right (hf0 t) (plateau_le_one _ _ _ _)
    _ ≤ ∫ t in (0 : ℝ)..T, f t :=
        intervalIntegral.integral_mono_interval hα hαT le_rfl
          (Filter.Eventually.of_forall hf0) (hf.intervalIntegrable _ _)

/-- Upper bound: the plateau on `[α, T + Δ]` is `1` on `[α + Δ, T]`. -/
lemma integral_le_plateau {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {α T Δ : ℝ}
    (hΔ : 0 < Δ) (hαT : α + Δ ≤ T) :
    ∫ t in (0 : ℝ)..T, f t ≤
      (∫ t in (0 : ℝ)..(α + Δ), f t) + ∫ t in α..(T + Δ), f t * plateau α (T + Δ) Δ t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := α + Δ)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  refine add_le_add le_rfl ?_
  calc ∫ t in (α + Δ)..T, f t = ∫ t in (α + Δ)..T, f t * plateau α (T + Δ) Δ t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hαT] at ht
        rw [plateau_eq_one hΔ ht.1 (by linarith [ht.2]), mul_one]
    _ ≤ ∫ t in α..(T + Δ), f t * plateau α (T + Δ) Δ t :=
        intervalIntegral.integral_mono_interval (by linarith) hαT (by linarith)
          (Filter.Eventually.of_forall fun t => mul_nonneg (hf0 t) (plateau_nonneg _ _ _ _))
          ((hf.mul (continuous_plateau _ _ _)).intervalIntegrable _ _)

end M17Red

open M17Red in
theorem m17_of_sfm
    (hS : ∃ Q : Polynomial ℝ, Q.natDegree ≤ 4 ∧ ∀ A B : ℝ, 0 < A → 0 < B → ∃ C T₀ : ℝ,
          ∀ α β Δ : ℝ, T₀ ≤ α → α + 2 * Δ ≤ β → β / Real.log β ^ A ≤ Δ →
            |(∫ t in α..β, ‖riemannZeta (1 / 2 + t * I)‖ ^ 4 * plateau α β Δ t) -
              ∫ t in α..β, Q.eval (Real.log t) * plateau α β Δ t| ≤ C * β / Real.log β ^ B) :
    ∃ c : ℕ → ℝ,
      (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 4) -
          T * ∑ j ∈ Finset.range 5, c j * Real.log T ^ (4 - j))
        =o[atTop] (fun T : ℝ => T) := by
  obtain ⟨Q, hQ, hSQ⟩ := hS
  obtain ⟨C, T₀, hC⟩ := hSQ 12 1 (by norm_num) (by norm_num)
  simp only [Real.rpow_one, Real.rpow_ofNat] at hC
  obtain ⟨CG, hCG0, hCG⟩ := GuthMaynard.integral_norm_riemannZeta_half_pow_four_le
  refine ⟨fun j => (antiP Q).coeff (4 - j), ?_⟩
  have hsum : ∀ T : ℝ, ∑ j ∈ Finset.range 5, (antiP Q).coeff (4 - j) * Real.log T ^ (4 - j) =
      (antiP Q).eval (Real.log T) := by
    intro T
    rw [Polynomial.eval_eq_sum_range' (n := 5) (by have := antiP_natDegree Q hQ; omega)]
    simp [Finset.sum_range_succ]
    ring
  simp_rw [hsum]
  have hf := continuous_zeta4
  have hf0 : ∀ t : ℝ, 0 ≤ ‖riemannZeta (1 / 2 + t * I)‖ ^ 4 := fun t => by positivity
  set α₀ := max T₀ 3 with hα₀
  have hα₀3 : 3 ≤ α₀ := le_max_right _ _
  set Mq := ∑ i ∈ Finset.range 5, |Q.coeff i| with hMq
  have hMq0 : 0 ≤ Mq := Finset.sum_nonneg fun i _ => abs_nonneg _
  set K₀ := |α₀ * (antiP Q).eval (Real.log α₀)| with hK₀
  set K := 3 * |C| + 48 * Mq + 2048 * CG with hK
  -- the core estimate `|G(T) − T P(log T)| ≤ K T / log T + K₀` for large `T`
  have key : ∀ᶠ T in atTop, |(∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 4) -
      T * (antiP Q).eval (Real.log T)| ≤ K * (T / Real.log T) + K₀ := by
    have hlo := (Real.isLittleO_pow_log_id_atTop (n := 12)).bound
      (c := 1 / (α₀ + 8)) (by positivity)
    filter_upwards [hlo, Real.tendsto_log_atTop.eventually_ge_atTop 2,
      eventually_ge_atTop (2 * α₀)] with T hlo hL hT
    set L := Real.log T with hLdef
    have hT0 : 0 < T := by linarith
    have hLpos : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hα₀pos : 0 < α₀ := by linarith
    have hlo' : L ^ 12 * (α₀ + 8) ≤ T := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), id,
        abs_of_pos hT0] at hlo
      rw [← le_div_iff₀ (by positivity)]
      linarith [show 1 / (α₀ + 8) * T = T / (α₀ + 8) by ring]
    have hL12 : 0 < L ^ 12 := by positivity
    set Δ := 2 * T / L ^ 12 with hΔdef
    have hΔpos : 0 < Δ := by positivity
    have hL12ge : 8 ≤ L ^ 12 := by
      calc (8 : ℝ) ≤ 2 ^ 12 := by norm_num
        _ ≤ L ^ 12 := by gcongr
    have hΔ4 : 4 * Δ ≤ T := by
      rw [hΔdef, mul_div_assoc', div_le_iff₀ hL12]; nlinarith
    have hα₀Δ : α₀ ≤ Δ := by
      rw [hΔdef, le_div_iff₀ hL12]; nlinarith
    have hα₀T : α₀ + 2 * Δ ≤ T := by linarith
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; norm_num at this; linarith
    have hq : ∀ t ∈ Set.Icc α₀ (2 * T), |Q.eval (Real.log t)| ≤ Mq * (2 * L) ^ 4 := by
      intro t ht
      apply abs_eval_le Q hQ
      · rw [Real.le_log_iff_exp_le (by linarith [ht.1])]
        have := Real.exp_one_lt_d9; norm_num at this; linarith [ht.1]
      · calc Real.log t ≤ Real.log (2 * T) := Real.log_le_log (by linarith [ht.1]) ht.2
          _ = Real.log 2 + L := Real.log_mul (by norm_num) hT0.ne'
          _ ≤ 2 * L := by linarith
    have hlogTΔ : L ≤ Real.log (T + Δ) := Real.log_le_log hT0 (by linarith)
    -- lower bound pieces
    have hE₁ := hC α₀ T Δ (le_max_left _ _) hα₀T (by rw [hΔdef]; gcongr; linarith)
    have hR₁ := integral_mul_plateau_sub (g := fun t => Q.eval (Real.log t)) hΔpos hα₀T
      (continuousOn_eval_log Q hα₀pos) (fun t ht => hq t ⟨ht.1, by linarith [ht.2]⟩)
    have hI₁ := integral_eval_log Q hQ hα₀pos (by linarith : α₀ ≤ T)
    have hlow := integral_plateau_le hf hf0 (Δ := Δ) hα₀pos.le (by linarith : α₀ ≤ T)
    -- upper bound pieces
    have hE₂ := hC α₀ (T + Δ) Δ (le_max_left _ _) (by linarith) (by
      calc (T + Δ) / Real.log (T + Δ) ^ 12 ≤ (2 * T) / L ^ 12 := by gcongr; linarith
        _ = Δ := rfl)
    have hR₂ := integral_mul_plateau_sub (g := fun t => Q.eval (Real.log t)) hΔpos
      (by linarith : α₀ + 2 * Δ ≤ T + Δ)
      (continuousOn_eval_log Q hα₀pos) (fun t ht => hq t ⟨ht.1, by linarith [ht.2]⟩)
    have hI₂ := integral_eval_log Q hQ hα₀pos (by linarith : α₀ ≤ T + Δ)
    have hI₃ := integral_eval_log Q hQ hT0 (by linarith : T ≤ T + Δ)
    have hB₃ : |∫ t in T..(T + Δ), Q.eval (Real.log t)| ≤ Mq * (2 * L) ^ 4 * Δ := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + Δ)
        (C := Mq * (2 * L) ^ 4) (f := fun t => Q.eval (Real.log t)) (by
          intro x hx
          rw [Set.uIoc_of_le (by linarith)] at hx
          exact hq x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      rwa [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hΔpos] at this
    have hup := integral_le_plateau hf hf0 hΔpos (by linarith : α₀ + Δ ≤ T)
    have hGM := hCG (α₀ + Δ) (by linarith)
    -- everything is `O(T / log T)`
    set X := T / L with hX
    have hX0 : 0 ≤ X := by positivity
    have hΔL4 : Δ * L ^ 4 ≤ X := by
      rw [hΔdef, hX, div_mul_eq_mul_div, div_le_div_iff₀ hL12 hLpos]
      have h7 : 2 ≤ L ^ 7 := le_trans hL (le_self_pow₀ hL1 (by norm_num))
      have : 2 * L ^ 5 ≤ L ^ 12 := by
        calc 2 * L ^ 5 ≤ L ^ 7 * L ^ 5 := mul_le_mul_of_nonneg_right h7 (by positivity)
          _ = L ^ 12 := by ring
      calc 2 * T * L ^ 4 * L = T * (2 * L ^ 5) := by ring
        _ ≤ T * L ^ 12 := by gcongr
    have hΔL9 : Δ * L ^ 9 ≤ X := by
      rw [hΔdef, hX, div_mul_eq_mul_div, div_le_div_iff₀ hL12 hLpos]
      have h2 : 2 ≤ L ^ 2 := le_trans hL (le_self_pow₀ hL1 (by norm_num))
      have : 2 * L ^ 10 ≤ L ^ 12 := by
        calc 2 * L ^ 10 ≤ L ^ 2 * L ^ 10 := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = L ^ 12 := by ring
      calc 2 * T * L ^ 9 * L = T * (2 * L ^ 10) := by ring
        _ ≤ T * L ^ 12 := by gcongr
    have b1 : C * T / L ≤ |C| * X := by
      rw [hX, mul_div_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hX0
    have b2 : C * (T + Δ) / Real.log (T + Δ) ≤ 2 * |C| * X := by
      calc C * (T + Δ) / Real.log (T + Δ) ≤ |C| * ((T + Δ) / Real.log (T + Δ)) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (le_abs_self C)
              (div_nonneg (by linarith) (by linarith))
        _ ≤ |C| * (2 * T / L) := by gcongr; linarith
        _ = 2 * |C| * X := by rw [hX]; ring
    have b3 : Mq * (2 * L) ^ 4 * Δ ≤ 16 * Mq * X := by
      calc Mq * (2 * L) ^ 4 * Δ = 16 * Mq * (Δ * L ^ 4) := by ring
        _ ≤ 16 * Mq * X := by gcongr
    have b5 : CG * (α₀ + Δ) * (1 + Real.log (α₀ + Δ)) ^ 9 ≤ 1024 * CG * X := by
      have h1 : 1 + Real.log (α₀ + Δ) ≤ 2 * L := by
        have := Real.log_le_log (by linarith) (by linarith : α₀ + Δ ≤ T); linarith
      have h0 : 0 ≤ 1 + Real.log (α₀ + Δ) := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ α₀ + Δ); linarith
      calc CG * (α₀ + Δ) * (1 + Real.log (α₀ + Δ)) ^ 9 ≤ CG * (2 * Δ) * (2 * L) ^ 9 := by
            gcongr; linarith
        _ = 1024 * CG * (Δ * L ^ 9) := by ring
        _ ≤ 1024 * CG * X := by gcongr
    have hK₀a := le_abs_self (α₀ * (antiP Q).eval (Real.log α₀))
    have hK₀b := neg_abs_le (α₀ * (antiP Q).eval (Real.log α₀))
    have hE₁' := abs_le.mp hE₁
    have hE₂' := abs_le.mp hE₂
    have hR₁' := abs_le.mp hR₁
    have hR₂' := abs_le.mp hR₂
    have hB₃' := abs_le.mp hB₃
    have hCG0' : 0 ≤ CG * X := mul_nonneg hCG0 hX0
    have hMq0' : 0 ≤ Mq * X := mul_nonneg hMq0 hX0
    have hC0' : 0 ≤ |C| * X := mul_nonneg (abs_nonneg C) hX0
    rw [abs_le]
    constructor
    · linarith
    · linarith
  rw [isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ T in atTop, K / Real.log T ≤ c / 2 :=
    (Tendsto.div_atTop tendsto_const_nhds Real.tendsto_log_atTop).eventually
      (ge_mem_nhds (half_pos hc))
  filter_upwards [key, h1, eventually_ge_atTop (K₀ / (c / 2)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1] with T hT h1 h2 hL hT1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < T by linarith)]
  have h3 : K * (T / Real.log T) ≤ c / 2 * T := by
    rw [show K * (T / Real.log T) = K / Real.log T * T by ring]
    exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : K₀ ≤ c / 2 * T := by
    rwa [div_le_iff₀ (half_pos hc), mul_comm] at h2
  linarith

/-- Milestone 17 as a sketch: the reduction `m17_of_sfm` applied to the published smoothed fourth
moment `ZetaFourthMoment.smoothed_fourth_moment` (the plateau weight is `plateau` unfolded). -/
theorem solution :
    ∃ c : ℕ → ℝ,
      (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * Complex.I)‖ ^ 4) -
          T * ∑ j ∈ Finset.range 5, c j * Real.log T ^ (4 - j))
        =o[Filter.atTop] (fun T : ℝ => T) :=
  m17_of_sfm ZetaFourthMoment.smoothed_fourth_moment
