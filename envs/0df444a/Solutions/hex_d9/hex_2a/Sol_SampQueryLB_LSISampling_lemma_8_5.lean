-- Prove2me | solution 1 for SampQueryLB.LSISampling.lemma_8_5
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T08:00:01.482871+00:00
-- url     : https://prove2.me/submissions/9556b704-17c5-4961-8f22-ec79c5f9b83a

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

/-!
# Lemma 8.5 — spherical density and tail comparison

Zhou, Suzuki, *Towards the Query Complexity of Sampling under Strong Log-Concavity and
Log-Sobolev Inequalities*, arXiv:2611.05813, §8.2, Lemma 8.5 and its proof in the appendix.

Write `γ_0 ∝ e^{-(3/4)‖x‖²}`, `s_u(x) = √d ⟨u, x⟩ / ‖x‖`, `c_d = Γ(d/2) / (√(πd) Γ((d-1)/2))`,
`q_d(s) = c_d (1 - s²/d)^{(d-3)/2}` on `|s| < √d`, and `p_d(a) = γ_0(|s_u| ≥ a)`.

* **Law of the latitude.** In orthonormal coordinates `x = (a, w)` with `a = ⟨u, x⟩`, the
  substitution `a = ‖w‖ τ` and the scaling `w ↦ w / √(1 + τ²)` show that `τ = a / ‖w‖` has a
  density proportional to `(1 + τ²)^{-d/2}`; the normalizing constant is the Student integral
  `∫ (1 + τ²)^{-d/2} dτ = √π Γ((d-1)/2) / Γ(d/2)`, and `s = √d τ / √(1 + τ²)` turns the density
  into `q_d`.
* **Normalizer.** Log-convexity of `Γ` gives `1 - 1/d ≤ √(2π) c_d ≤ 1`.
* **Pointwise comparison.** `log(1 - v)` is bounded above by its tangent line at `v = 3/d` and
  below by `-v/(1 - v)`.
* **Tails.** `Φ(s) = (1 - s²/d)^{(d-1)/2} / s` has derivative
  `-((d-1)/d) (1 - s²/d)^{(d-3)/2} - (1 - s²/d)^{(d-1)/2} / s²`, which gives the Mills-type
  bounds; the shell `t - 10⁻³/t ≤ |s| < t` is controlled by its width times the density.

The constants are `D = 10⁴`, `c_- = 2·(15/17)·0.99/√(2π)`, `c_+ = 2·1.01/√(2π)`.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.LatitudeLaw

/-! ## A Student-type integral -/

/-- `∫ (1+τ²)^{-p} dτ = √π Γ(p - 1/2) / Γ(p)` for `p > 1/2`. -/
theorem lintegral_one_add_sq_rpow_neg {p : ℝ} (hp : 1 / 2 < p) :
    ∫⁻ τ : ℝ, ENNReal.ofReal ((1 + τ ^ 2) ^ (-p)) =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.Gamma (p - 1 / 2) / Real.Gamma p) := by
  have hp0 : 0 < p := by linarith
  have hGp : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp0
  set F : ℝ → ℝ → ℝ≥0∞ := fun τ r =>
    ENNReal.ofReal (r ^ (p - 1) * Real.exp (-((1 + τ ^ 2) * r))) with hF
  -- integrating in `r` first
  have hinner1 : ∀ τ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), F τ r =
      ENNReal.ofReal (Real.Gamma p) * ENNReal.ofReal ((1 + τ ^ 2) ^ (-p)) := by
    intro τ
    have hpos : 0 < 1 + τ ^ 2 := by positivity
    have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p) (r := 1 + τ ^ 2) hp0 hpos
    have hval : 0 < (1 / (1 + τ ^ 2)) ^ p * Real.Gamma p := by positivity
    have hint : IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-((1 + τ ^ 2) * t)))
        (Set.Ioi 0) := Integrable.of_integral_ne_zero (by rw [hI]; exact hval.ne')
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun t : ℝ => t ^ (p - 1) * Real.exp (-((1 + τ ^ 2) * t)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
        mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
    rw [hF, ← ofReal_integral_eq_lintegral_ofReal hint hnn, hI, ← ENNReal.ofReal_mul hGp.le]
    congr 1
    rw [one_div, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, mul_comm]
  -- integrating in `τ` first
  have hinner2 : ∀ r ∈ Set.Ioi (0 : ℝ), ∫⁻ τ : ℝ, F τ r =
      ENNReal.ofReal (Real.sqrt Real.pi * (Real.exp (-r) * r ^ (p - 1 / 2 - 1))) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    have hsplit : ∀ τ : ℝ, F τ r =
        ENNReal.ofReal (r ^ (p - 1) * Real.exp (-r)) * ENNReal.ofReal (Real.exp (-r * τ ^ 2)) := by
      intro τ
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
      simp only [hF]
      rw [show -((1 + τ ^ 2) * r) = -r + -r * τ ^ 2 by ring]
    have hgauss : ∫⁻ τ : ℝ, ENNReal.ofReal (Real.exp (-r * τ ^ 2)) =
        ENNReal.ofReal (Real.sqrt (Real.pi / r)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hr0)
        (Filter.Eventually.of_forall fun τ => (Real.exp_pos _).le), integral_gaussian]
    simp_rw [hsplit]
    rw [lintegral_const_mul _ (by fun_prop), hgauss, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : Real.sqrt (Real.pi / r) = Real.sqrt Real.pi * r ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow r, Real.rpow_neg hr0.le, div_eq_mul_inv]
    have h2 : r ^ (p - 1 / 2 - 1) = r ^ (p - 1) * r ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_add hr0]
      congr 1
      ring
    rw [h1, h2]
    ring
  have hmeas : Measurable (Function.uncurry F) := by
    rw [hF]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_snd.pow_const _).mul
        (Real.measurable_exp.comp (((measurable_const.add (measurable_fst.pow_const 2)).mul
          measurable_snd).neg)))
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure ℝ))
    (ν := volume.restrict (Set.Ioi (0 : ℝ))) (f := F) hmeas.aemeasurable
  have hL : ∫⁻ τ : ℝ, ∫⁻ r in Set.Ioi (0 : ℝ), F τ r =
      ENNReal.ofReal (Real.Gamma p) * ∫⁻ τ : ℝ, ENNReal.ofReal ((1 + τ ^ 2) ^ (-p)) := by
    simp_rw [hinner1]
    rw [lintegral_const_mul _ (by fun_prop)]
  have hR : ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ τ : ℝ, F τ r =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.Gamma (p - 1 / 2)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner2]
    have hq : 0 < p - 1 / 2 := by linarith
    have hint : IntegrableOn (fun r : ℝ => Real.sqrt Real.pi *
        (Real.exp (-r) * r ^ (p - 1 / 2 - 1))) (Set.Ioi 0) :=
      (Real.GammaIntegral_convergent hq).const_mul _
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        fun r : ℝ => Real.sqrt Real.pi * (Real.exp (-r) * r ^ (p - 1 / 2 - 1)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
        mul_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hr) _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
      ← Real.Gamma_eq_integral hq]
  rw [hL, hR] at hswap
  rw [ENNReal.ofReal_div_of_pos hGp, ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hGp).ne'
    ENNReal.ofReal_ne_top, hswap]

/-! ## Coordinates adapted to the direction `u` -/

/-- Orthonormal coordinates adapted to a unit vector `u`: the first coordinate is `⟪u, ·⟫`. -/
theorem exists_coords (m : ℕ) (u : EuclideanSpace ℝ (Fin (m + 1))) (hu : ‖u‖ = 1) :
    ∃ E : ℝ × (Fin m → ℝ) → EuclideanSpace ℝ (Fin (m + 1)),
      MeasurePreserving E (volume.prod volume) volume ∧
      (∀ a w, ⟪u, E (a, w)⟫ = a) ∧
      (∀ a w, ‖E (a, w)‖ ^ 2 = a ^ 2 + ∑ i, w i ^ 2) := by
  classical
  have hv : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict (fun _ => u)) := by
    refine ⟨fun i => hu, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (m + 1)) (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (m + 1))) (by simp) hv
  have hb0 : b 0 = u := hb 0 (Set.mem_singleton 0)
  have h₁ : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have h₂ : MeasurePreserving
      (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1))) volume volume :=
    PiLp.volume_preserving_toLp (Fin (m + 1))
  have h₃ : MeasurePreserving b.repr.symm volume volume := b.measurePreserving_repr_symm
  refine ⟨fun p => b.repr.symm (WithLp.toLp 2
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p)),
    h₃.comp (h₂.comp h₁), ?_, ?_⟩
  · intro a w
    rw [← hb0, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    simp
  · intro a w
    rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

/-! ## The law of `⟪u, x⟫ / ‖x‖` under a radial Gaussian weight -/

/-- Sum of squares of the coordinates. -/
def N2 {m : ℕ} (w : Fin m → ℝ) : ℝ := ∑ i, w i ^ 2

theorem N2_nonneg {m : ℕ} (w : Fin m → ℝ) : 0 ≤ N2 w :=
  Finset.sum_nonneg fun i _ => sq_nonneg (w i)

theorem N2_smul {m : ℕ} (c : ℝ) (w : Fin m → ℝ) : N2 (c • w) = c ^ 2 * N2 w := by
  simp only [N2, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem measurable_N2 {m : ℕ} : Measurable (N2 : (Fin m → ℝ) → ℝ) :=
  Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2

theorem N2_pos {m : ℕ} {w : Fin m → ℝ} (hw : w ≠ 0) : 0 < N2 w := by
  rcases (N2_nonneg w).lt_or_eq with h | h
  · exact h
  · exfalso
    apply hw
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).mp h.symm i
      (Finset.mem_univ i)
    simpa using this

/-- Scaling `w ↦ c w` in the weighted Gaussian integral over `ℝ^m`. -/
theorem lintegral_scaled (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫⁻ w : Fin m → ℝ, ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * (N2 w * c ^ 2)))) =
      ENNReal.ofReal ((c ^ (m + 1))⁻¹) *
        ∫⁻ w : Fin m → ℝ, ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * N2 w))) := by
  set φ : (Fin m → ℝ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.sqrt (N2 z) * Real.exp (-(3 / 4 * N2 z))) with hφ
  have hφm : Measurable φ :=
    ENNReal.measurable_ofReal.comp ((measurable_N2.sqrt).mul
      (Real.measurable_exp.comp ((measurable_const.mul measurable_N2).neg)))
  have h1 : ∀ w : Fin m → ℝ, φ (c • w) =
      ENNReal.ofReal c *
        ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * (N2 w * c ^ 2)))) := by
    intro w
    rw [← ENNReal.ofReal_mul hc.le]
    simp only [hφ, N2_smul]
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_comm (c ^ 2) (N2 w), mul_assoc]
  have h2 : ∫⁻ w : Fin m → ℝ, φ (c • w) = ENNReal.ofReal ((c ^ m)⁻¹) * ∫⁻ z, φ z := by
    have hmap := Measure.map_addHaar_smul (volume : Measure (Fin m → ℝ)) hc.ne'
    rw [← lintegral_map hφm (measurable_const_smul c), hmap, lintegral_smul_measure]
    simp [abs_of_pos (pow_pos hc _)]
  have h3 : ∫⁻ w : Fin m → ℝ, φ (c • w) = ENNReal.ofReal c *
      ∫⁻ w : Fin m → ℝ, ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * (N2 w * c ^ 2)))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr h1
  calc ∫⁻ w : Fin m → ℝ, ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * (N2 w * c ^ 2))))
      = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c *
          ∫⁻ w : Fin m → ℝ, ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * (N2 w * c ^ 2))))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, inv_mul_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal c⁻¹ * (ENNReal.ofReal ((c ^ m)⁻¹) * ∫⁻ z, φ z) := by rw [← h3, h2]
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le, pow_succ, mul_inv, mul_comm c⁻¹]

/-- The law of `⟪u, x⟫ / ‖x‖` under a radial Gaussian weight, in the variable `τ`. -/
theorem radial_pushforward (k : ℕ) (u : EuclideanSpace ℝ (Fin (k + 2))) (hu : ‖u‖ = 1)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (k + 2)),
        g (⟪u, x⟫ / ‖x‖) * ENNReal.ofReal (Real.exp (-(3 / 4 * ‖x‖ ^ 2))) =
      (∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * N2 w)))) *
        ∫⁻ τ : ℝ, g (τ / Real.sqrt (1 + τ ^ 2)) *
          ENNReal.ofReal ((Real.sqrt (1 + τ ^ 2) ^ (k + 2))⁻¹) := by
  obtain ⟨E, hE, hE1, hE2⟩ := exists_coords (k + 1) u hu
  set Φ : EuclideanSpace ℝ (Fin (k + 2)) → ℝ≥0∞ := fun x =>
    g (⟪u, x⟫ / ‖x‖) * ENNReal.ofReal (Real.exp (-(3 / 4 * ‖x‖ ^ 2))) with hΦ
  have hΦm : Measurable Φ :=
    (hg.comp ((measurable_const.inner measurable_id).div measurable_norm)).mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul (measurable_norm.pow_const 2)).neg)))
  set Ψ : ℝ → (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun a w =>
    g (a / Real.sqrt (a ^ 2 + N2 w)) * ENNReal.ofReal (Real.exp (-(3 / 4 * (a ^ 2 + N2 w))))
    with hΨ
  have hΦE : ∀ a w, Φ (E (a, w)) = Ψ a w := by
    intro a w
    have hn2 : ‖E (a, w)‖ ^ 2 = a ^ 2 + N2 w := hE2 a w
    have hn : ‖E (a, w)‖ = Real.sqrt (a ^ 2 + N2 w) := by
      rw [← hn2, Real.sqrt_sq (norm_nonneg _)]
    simp only [hΦ, hΨ, hE1, hn2]
    rw [hn]
  have hae : ∀ᵐ w : Fin (k + 1) → ℝ, 0 < N2 w := by
    have h0 : (volume : Measure (Fin (k + 1) → ℝ)) {0} = 0 := measure_singleton 0
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) h0
    have hw' : ¬ 0 < N2 w := hw
    by_contra hne
    exact hw' (N2_pos fun h => hne (Set.mem_singleton_iff.mpr h))
  have hslice : ∀ w : Fin (k + 1) → ℝ, 0 < N2 w → ∫⁻ a, Ψ a w =
      ENNReal.ofReal (Real.sqrt (N2 w)) * ∫⁻ τ : ℝ, g (τ / Real.sqrt (1 + τ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(3 / 4 * (N2 w * (1 + τ ^ 2))))) := by
    intro w hw
    have hr0 : 0 < Real.sqrt (N2 w) := Real.sqrt_pos.mpr hw
    have hr2 : Real.sqrt (N2 w) ^ 2 = N2 w := Real.sq_sqrt hw.le
    have hfm : Measurable fun a => Ψ a w :=
      (hg.comp (measurable_id.div ((measurable_id.pow_const 2).add measurable_const).sqrt)).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul ((measurable_id.pow_const 2).add measurable_const)).neg)))
    have hscale : ∫⁻ τ : ℝ, Ψ (Real.sqrt (N2 w) * τ) w =
        ENNReal.ofReal (Real.sqrt (N2 w))⁻¹ * ∫⁻ a, Ψ a w := by
      rw [← lintegral_map hfm (measurable_const_mul (Real.sqrt (N2 w))),
        Real.map_volume_mul_left hr0.ne', lintegral_smul_measure, abs_of_pos (inv_pos.mpr hr0)]
      rfl
    have hpt : ∀ τ : ℝ, Ψ (Real.sqrt (N2 w) * τ) w = g (τ / Real.sqrt (1 + τ ^ 2)) *
        ENNReal.ofReal (Real.exp (-(3 / 4 * (N2 w * (1 + τ ^ 2))))) := by
      intro τ
      have e1 : (Real.sqrt (N2 w) * τ) ^ 2 + N2 w = N2 w * (1 + τ ^ 2) := by
        rw [mul_pow, hr2]; ring
      have e2 : Real.sqrt (N2 w * (1 + τ ^ 2)) = Real.sqrt (N2 w) * Real.sqrt (1 + τ ^ 2) :=
        Real.sqrt_mul hw.le _
      simp only [hΨ]
      rw [e1, e2, mul_div_mul_left _ _ hr0.ne']
    calc ∫⁻ a, Ψ a w = ENNReal.ofReal (Real.sqrt (N2 w)) *
          (ENNReal.ofReal (Real.sqrt (N2 w))⁻¹ * ∫⁻ a, Ψ a w) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hr0.le, mul_inv_cancel₀ hr0.ne',
            ENNReal.ofReal_one, one_mul]
      _ = ENNReal.ofReal (Real.sqrt (N2 w)) * ∫⁻ τ : ℝ, Ψ (Real.sqrt (N2 w) * τ) w := by
          rw [hscale]
      _ = _ := by simp only [hpt]
  have hmeas2 : Measurable fun p : (Fin (k + 1) → ℝ) × ℝ =>
      g (p.2 / Real.sqrt (1 + p.2 ^ 2)) *
        ENNReal.ofReal (Real.sqrt (N2 p.1) * Real.exp (-(3 / 4 * (N2 p.1 * (1 + p.2 ^ 2))))) :=
    (hg.comp (measurable_snd.div (measurable_const.add (measurable_snd.pow_const 2)).sqrt)).mul
      (ENNReal.measurable_ofReal.comp (((measurable_N2.comp measurable_fst).sqrt).mul
        (Real.measurable_exp.comp ((measurable_const.mul ((measurable_N2.comp measurable_fst).mul
          (measurable_const.add (measurable_snd.pow_const 2)))).neg))))
  have hτm : Measurable fun τ : ℝ => g (τ / Real.sqrt (1 + τ ^ 2)) *
      ENNReal.ofReal ((Real.sqrt (1 + τ ^ 2) ^ (k + 2))⁻¹) :=
    (hg.comp (measurable_id.div (measurable_const.add (measurable_id.pow_const 2)).sqrt)).mul
      (ENNReal.measurable_ofReal.comp
        (((measurable_const.add (measurable_id.pow_const 2)).sqrt.pow_const (k + 2)).inv))
  calc ∫⁻ x, Φ x = ∫⁻ p, Φ (E p) ∂(volume.prod volume) := (hE.lintegral_comp hΦm).symm
    _ = ∫⁻ w, ∫⁻ a, Φ (E (a, w)) :=
        lintegral_prod_symm _ (hΦm.comp hE.measurable).aemeasurable
    _ = ∫⁻ w, ∫⁻ a, Ψ a w := by simp only [hΦE]
    _ = ∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (Real.sqrt (N2 w)) *
          ∫⁻ τ : ℝ, g (τ / Real.sqrt (1 + τ ^ 2)) *
            ENNReal.ofReal (Real.exp (-(3 / 4 * (N2 w * (1 + τ ^ 2))))) :=
        lintegral_congr_ae (hae.mono fun w hw => hslice w hw)
    _ = ∫⁻ w : Fin (k + 1) → ℝ, ∫⁻ τ : ℝ, g (τ / Real.sqrt (1 + τ ^ 2)) *
          ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * (N2 w * (1 + τ ^ 2))))) := by
        refine lintegral_congr fun w => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun τ => ?_
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        ring
    _ = ∫⁻ τ : ℝ, ∫⁻ w : Fin (k + 1) → ℝ, g (τ / Real.sqrt (1 + τ ^ 2)) *
          ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * (N2 w * (1 + τ ^ 2))))) :=
        lintegral_lintegral_swap hmeas2.aemeasurable
    _ = ∫⁻ τ : ℝ, g (τ / Real.sqrt (1 + τ ^ 2)) *
          (ENNReal.ofReal ((Real.sqrt (1 + τ ^ 2) ^ (k + 2))⁻¹) *
            ∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * N2 w)))) := by
        refine lintegral_congr fun τ => ?_
        have hc : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hsc := lintegral_scaled (k + 1) hc
        rw [Real.sq_sqrt (by positivity)] at hsc
        have hwm : Measurable fun w : Fin (k + 1) → ℝ =>
            ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * (N2 w * (1 + τ ^ 2))))) :=
          ENNReal.measurable_ofReal.comp ((measurable_N2.sqrt).mul
            (Real.measurable_exp.comp ((measurable_const.mul
              (measurable_N2.mul measurable_const)).neg)))
        rw [lintegral_const_mul _ hwm, hsc]
    _ = _ := by
        rw [← lintegral_const_mul _ hτm]
        refine lintegral_congr fun τ => ?_
        ring

/-! ## Change of variables `s = √d τ / √(1 + τ²)` -/

theorem sqrt_pow_inv {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (Real.sqrt x ^ n)⁻¹ = x ^ (-((n : ℝ) / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
  congr 1
  ring

/-- Change of variables `s = √D τ / √(1 + τ²)` from the line onto `(-√D, √D)`. -/
theorem lintegral_Ioo_eq {D : ℝ} (hD : 0 < D) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Ioo (-Real.sqrt D) (Real.sqrt D), g s =
      ∫⁻ τ : ℝ, ENNReal.ofReal (Real.sqrt D / Real.sqrt (1 + τ ^ 2) ^ 3) *
        g (Real.sqrt D * τ / Real.sqrt (1 + τ ^ 2)) := by
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hc : ∀ τ : ℝ, 0 < Real.sqrt (1 + τ ^ 2) := fun τ => Real.sqrt_pos.mpr (by positivity)
  have hc2 : ∀ τ : ℝ, Real.sqrt (1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := fun τ =>
    Real.sq_sqrt (by positivity)
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => Real.sqrt D * τ / Real.sqrt (1 + τ ^ 2))
      (Real.sqrt D / Real.sqrt (1 + τ ^ 2) ^ 3) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ : ℝ => 1 + τ ^ 2) (2 * τ) τ := by
      simpa using ((hasDerivAt_id τ).pow 2).const_add 1
    have h2 := h1.sqrt (by positivity)
    have h3 : HasDerivAt (fun τ : ℝ => Real.sqrt D * τ) (Real.sqrt D) τ := by
      simpa using (hasDerivAt_id τ).const_mul (Real.sqrt D)
    have h4 := h3.div h2 (hc τ).ne'
    have e : ∀ c : ℝ, 0 < c → c ^ 2 = 1 + τ ^ 2 →
        (Real.sqrt D * c - Real.sqrt D * τ * (2 * τ / (2 * c))) / c ^ 2 =
          Real.sqrt D / c ^ 3 := by
      intro c hc0 hcsq
      have e2 : c ^ 2 - τ ^ 2 = 1 := by linarith
      calc (Real.sqrt D * c - Real.sqrt D * τ * (2 * τ / (2 * c))) / c ^ 2
          = Real.sqrt D * (c ^ 2 - τ ^ 2) / c ^ 3 := by
            field_simp
        _ = Real.sqrt D / c ^ 3 := by rw [e2, mul_one]
    exact h4.congr_deriv (e _ (hc τ) (hc2 τ))
  have hmono : StrictMono (fun τ : ℝ => Real.sqrt D * τ / Real.sqrt (1 + τ ^ 2)) := by
    refine strictMono_of_deriv_pos fun τ => ?_
    rw [(hderiv τ).deriv]
    have := hc τ
    positivity
  have himg : (fun τ : ℝ => Real.sqrt D * τ / Real.sqrt (1 + τ ^ 2)) '' Set.univ =
      Set.Ioo (-Real.sqrt D) (Real.sqrt D) := by
    ext s
    constructor
    · rintro ⟨τ, -, rfl⟩
      have hcτ := hc τ
      have habs : |τ| < Real.sqrt (1 + τ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      obtain ⟨hl, hr⟩ := abs_lt.mp habs
      constructor
      · rw [lt_div_iff₀ hcτ]
        nlinarith
      · rw [div_lt_iff₀ hcτ]
        nlinarith
    · rintro ⟨hl, hr⟩
      have hs2 : s ^ 2 < D := by
        have := sq_lt_sq' hl hr
        rwa [Real.sq_sqrt hD.le] at this
      have he : 0 < Real.sqrt (D - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
      have he2 : Real.sqrt (D - s ^ 2) ^ 2 = D - s ^ 2 := Real.sq_sqrt (by linarith)
      refine ⟨s / Real.sqrt (D - s ^ 2), Set.mem_univ _, ?_⟩
      have h1 : 1 + (s / Real.sqrt (D - s ^ 2)) ^ 2 = D / Real.sqrt (D - s ^ 2) ^ 2 := by
        rw [div_pow, he2]
        field_simp [(by linarith : D - s ^ 2 ≠ 0)]
        ring
      show Real.sqrt D * (s / Real.sqrt (D - s ^ 2)) /
        Real.sqrt (1 + (s / Real.sqrt (D - s ^ 2)) ^ 2) = s
      rw [h1, Real.sqrt_div hD.le, Real.sqrt_sq he.le]
      field_simp
  have key := lintegral_image_eq_lintegral_abs_deriv_mul (s := Set.univ) MeasurableSet.univ
    (fun τ _ => (hderiv τ).hasDerivWithinAt) hmono.injective.injOn g
  rw [himg, Measure.restrict_univ] at key
  rw [key]
  refine lintegral_congr fun τ => ?_
  have := hc τ
  rw [abs_of_pos (by positivity)]

/-! ## The law of the latitude under `γ_0` -/

/-- The normalizer `c_d = Γ(d/2) / (√(πd) Γ((d-1)/2))`, as a function of a real parameter. -/
noncomputable def cd (D : ℝ) : ℝ :=
  Real.Gamma (D / 2) / (Real.sqrt (Real.pi * D) * Real.Gamma ((D - 1) / 2))

theorem latDensity_eq (d : ℕ) (s : ℝ) :
    latDensity d s =
      if |s| < Real.sqrt d then cd d * (1 - s ^ 2 / d) ^ (((d : ℝ) - 3) / 2) else 0 := rfl

theorem lat_eq (d : ℕ) (u x : Point d) : lat d u x = Real.sqrt d * (⟪u, x⟫ / ‖x‖) := by
  unfold lat
  split_ifs with h
  · simp [h]
  · rw [mul_div_assoc]

theorem measurable_lat (d : ℕ) (u : Point d) : Measurable (lat d u) := by
  have h : lat d u = fun x => Real.sqrt d * (⟪u, x⟫ / ‖x‖) := funext (lat_eq d u)
  rw [h]
  exact measurable_const.mul ((measurable_const.inner measurable_id).div measurable_norm)

theorem measurable_latDensity (d : ℕ) : Measurable (latDensity d) := by
  have h : latDensity d = fun s : ℝ =>
      if |s| < Real.sqrt d then cd d * (1 - s ^ 2 / d) ^ (((d : ℝ) - 3) / 2) else 0 :=
    funext (latDensity_eq d)
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_abs measurable_const)
    (measurable_const.mul ((measurable_const.sub
      ((measurable_id.pow_const 2).div_const _)).pow_const _)) measurable_const

theorem integral_exp_neg_baseB_pos (d : ℕ) : 0 < ∫ x : Point d, Real.exp (-baseB d x) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Point d) (b := 3 / 4)
    (by norm_num)
  have heq : (fun x : Point d => Real.exp (-baseB d x)) =
      fun v : Point d => Real.exp (-(3 / 4 : ℝ) * ‖v‖ ^ 2) := by
    funext x
    unfold baseB
    rw [neg_mul]
  rw [heq, h]
  positivity

theorem integrable_exp_neg_baseB (d : ℕ) :
    Integrable (fun x : Point d => Real.exp (-baseB d x)) :=
  Integrable.of_integral_ne_zero (integral_exp_neg_baseB_pos d).ne'

theorem partition_baseB (d : ℕ) :
    partition (baseB d) = ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_baseB d)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  rfl

theorem partition_baseB_ne_zero (d : ℕ) : partition (baseB d) ≠ 0 := by
  rw [partition_baseB]
  exact (ENNReal.ofReal_pos.mpr (integral_exp_neg_baseB_pos d)).ne'

theorem partition_baseB_ne_top (d : ℕ) : partition (baseB d) ≠ ⊤ := by
  rw [partition_baseB]
  exact ENNReal.ofReal_ne_top

/-- The law of the latitude under `γ_0` has density `q_d`. -/
theorem map_lat_eq (d : ℕ) (hd : 2 ≤ d) (u : Point d) (hu : ‖u‖ = 1) :
    (gamma0 d).map (lat d u) = volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : ℝ, dd = ((k + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hdd2 : 2 ≤ dd := by
    rw [hdd]
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hdd0 : 0 < dd := by linarith
  have hsdd : 0 < Real.sqrt dd := Real.sqrt_pos.mpr hdd0
  set K : ℝ≥0∞ :=
    ∫⁻ w : Fin (k + 1) → ℝ, ENNReal.ofReal (Real.sqrt (N2 w) * Real.exp (-(3 / 4 * N2 w)))
    with hK
  have hG1 : 0 < Real.Gamma (dd / 2 - 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (dd / 2) := Real.Gamma_pos_of_pos (by linarith)
  set C : ℝ := Real.sqrt Real.pi * Real.Gamma (dd / 2 - 1 / 2) / Real.Gamma (dd / 2) with hC
  have hCpos : 0 < C := by positivity
  have hw : ∀ τ : ℝ, (Real.sqrt (1 + τ ^ 2) ^ (k + 2))⁻¹ = (1 + τ ^ 2) ^ (-(dd / 2)) := by
    intro τ
    rw [hdd]
    exact sqrt_pow_inv (by positivity) (k + 2)
  have hdensm : Measurable (gibbsDensity (baseB (k + 2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_norm.pow_const 2)).neg))
  -- the pushforward formula for a general test function
  have hpush : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ x : Point (k + 2), gibbsDensity (baseB (k + 2)) x * g (lat (k + 2) u x) =
        K * ∫⁻ τ : ℝ, g (Real.sqrt dd * τ / Real.sqrt (1 + τ ^ 2)) *
          ENNReal.ofReal ((1 + τ ^ 2) ^ (-(dd / 2))) := by
    intro g hg
    have h := radial_pushforward k u hu (fun r => g (Real.sqrt dd * r))
      (hg.comp (measurable_const.mul measurable_id))
    simp only [hw] at h
    calc ∫⁻ x : Point (k + 2), gibbsDensity (baseB (k + 2)) x * g (lat (k + 2) u x)
        = ∫⁻ x : EuclideanSpace ℝ (Fin (k + 2)), g (Real.sqrt dd * (⟪u, x⟫ / ‖x‖)) *
            ENNReal.ofReal (Real.exp (-(3 / 4 * ‖x‖ ^ 2))) := by
          refine lintegral_congr fun x => ?_
          rw [lat_eq, mul_comm, ← hdd]
          rfl
      _ = _ := by
          simp only [mul_div_assoc]
          exact h
  have hZ : partition (baseB (k + 2)) = K * ENNReal.ofReal C := by
    have h := hpush (fun _ => 1) measurable_const
    simp only [mul_one, one_mul] at h
    rw [lintegral_one_add_sq_rpow_neg (p := dd / 2) (by linarith)] at h
    exact h
  have hZ0 : partition (baseB (k + 2)) ≠ 0 := partition_baseB_ne_zero _
  have hZt : partition (baseB (k + 2)) ≠ ⊤ := partition_baseB_ne_top _
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hCpos).ne'
  have hK0 : K ≠ 0 := by
    intro h
    rw [h, zero_mul] at hZ
    exact hZ0 hZ
  have hKt : K ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_mul hC0] at hZ
    exact hZt hZ
  have hZK : (partition (baseB (k + 2)))⁻¹ * K = ENNReal.ofReal C⁻¹ := by
    rw [hZ, ENNReal.mul_inv (Or.inl hK0) (Or.inl hKt), mul_comm K⁻¹, mul_assoc,
      ENNReal.inv_mul_cancel hK0 hKt, mul_one, ENNReal.ofReal_inv_of_pos hCpos]
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hL : ∫⁻ s, g s ∂((gamma0 (k + 2)).map (lat (k + 2) u)) =
      ENNReal.ofReal C⁻¹ * ∫⁻ τ : ℝ, g (Real.sqrt dd * τ / Real.sqrt (1 + τ ^ 2)) *
          ENNReal.ofReal ((1 + τ ^ 2) ^ (-(dd / 2))) := by
    rw [lintegral_map hg (measurable_lat _ u), ← hZK, mul_assoc, ← hpush g hg]
    unfold gamma0 gibbs
    have hgl : Measurable fun x : Point (k + 2) => g (lat (k + 2) u x) :=
      hg.comp (measurable_lat _ u)
    rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hdensm hgl]
    rfl
  have hR : ∫⁻ s, g s ∂(volume.withDensity fun s => ENNReal.ofReal (latDensity (k + 2) s)) =
      ∫⁻ s in Set.Ioo (-Real.sqrt dd) (Real.sqrt dd),
        ENNReal.ofReal (cd dd * (1 - s ^ 2 / dd) ^ ((dd - 3) / 2)) * g s := by
    have hqm : Measurable fun s : ℝ => ENNReal.ofReal (latDensity (k + 2) s) :=
      ENNReal.measurable_ofReal.comp (measurable_latDensity _)
    rw [lintegral_withDensity_eq_lintegral_mul _ hqm hg,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s => ?_
    simp only [Pi.mul_apply, latDensity_eq, ← hdd]
    by_cases hs : |s| < Real.sqrt dd
    · rw [Set.indicator_of_mem (show s ∈ Set.Ioo (-Real.sqrt dd) (Real.sqrt dd) from abs_lt.mp hs),
        if_pos hs]
    · rw [Set.indicator_of_notMem (fun h : s ∈ Set.Ioo (-Real.sqrt dd) (Real.sqrt dd) =>
        hs (abs_lt.mpr h)), if_neg hs]
      simp
  rw [hL, hR, lintegral_Ioo_eq hdd0, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun τ => ?_
  have hx : 0 < 1 + τ ^ 2 := by positivity
  have hc : 0 < Real.sqrt (1 + τ ^ 2) := Real.sqrt_pos.mpr hx
  have hc2 : Real.sqrt (1 + τ ^ 2) ^ 2 = 1 + τ ^ 2 := Real.sq_sqrt hx.le
  have e1 : 1 - (Real.sqrt dd * τ / Real.sqrt (1 + τ ^ 2)) ^ 2 / dd = (1 + τ ^ 2)⁻¹ := by
    rw [div_pow, mul_pow, Real.sq_sqrt hdd0.le, hc2]
    field_simp
    ring
  have e2 : (Real.sqrt (1 + τ ^ 2) ^ 3)⁻¹ = (1 + τ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    have := sqrt_pow_inv hx 3
    rw [this]
    norm_num
  have e3 : C⁻¹ = cd dd * Real.sqrt dd := by
    rw [hC, cd, Real.sqrt_mul Real.pi_pos.le, show (dd - 1) / 2 = dd / 2 - 1 / 2 by ring]
    field_simp
  have key : C⁻¹ * (1 + τ ^ 2) ^ (-(dd / 2)) =
      Real.sqrt dd / Real.sqrt (1 + τ ^ 2) ^ 3 *
        (cd dd * (1 - (Real.sqrt dd * τ / Real.sqrt (1 + τ ^ 2)) ^ 2 / dd) ^ ((dd - 3) / 2)) := by
    have e4 : Real.sqrt dd / Real.sqrt (1 + τ ^ 2) ^ 3 =
        Real.sqrt dd * (1 + τ ^ 2) ^ (-(3 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, e2]
    rw [e1, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, e4, e3,
      show -(dd / 2) = -(3 / 2 : ℝ) + -((dd - 3) / 2) by ring, Real.rpow_add hx]
    ring
  have hcd : 0 ≤ cd dd := by
    unfold cd
    have : 0 < Real.Gamma ((dd - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  rw [← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity),
    ← key, ENNReal.ofReal_mul (by positivity)]
  ring

/-! ## Gamma ratio -/

/-- Log-convexity of `Γ` at the midpoint: `Γ((s+t)/2)² ≤ Γ(s) Γ(t)`. -/
theorem Gamma_mid_sq_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Real.Gamma ((s + t) / 2) ^ 2 ≤ Real.Gamma s * Real.Gamma t := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show 1 / 2 * s + 1 / 2 * t = (s + t) / 2 by ring] at h
  have hG : 0 ≤ Real.Gamma ((s + t) / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hs' := (Real.Gamma_pos_of_pos hs).le
  have ht' := (Real.Gamma_pos_of_pos ht).le
  calc Real.Gamma ((s + t) / 2) ^ 2
      ≤ (Real.Gamma s ^ (1 / 2 : ℝ) * Real.Gamma t ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hG h 2
    _ = Real.Gamma s * Real.Gamma t := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hs', Real.sq_sqrt ht']

/-- `1 - 1/d ≤ √(2π) c_d ≤ 1`. -/
theorem cd_bounds {D : ℝ} (hD : 2 ≤ D) :
    0 < cd D ∧ 1 - 1 / D ≤ cd D * Real.sqrt (2 * Real.pi) ∧
      cd D * Real.sqrt (2 * Real.pi) ≤ 1 := by
  have hz : 0 < (D - 1) / 2 := by linarith
  have hD0 : 0 < D := by linarith
  have hGz : 0 < Real.Gamma ((D - 1) / 2) := Real.Gamma_pos_of_pos hz
  have hGD : 0 < Real.Gamma (D / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hU : Real.Gamma (D / 2) ^ 2 ≤ (D - 1) / 2 * Real.Gamma ((D - 1) / 2) ^ 2 := by
    have h := Gamma_mid_sq_le hz (by linarith : 0 < (D - 1) / 2 + 1)
    rw [show ((D - 1) / 2 + ((D - 1) / 2 + 1)) / 2 = D / 2 by ring,
      Real.Gamma_add_one hz.ne'] at h
    exact h.trans_eq (by ring)
  have hL : ((D - 1) / 2 * Real.Gamma ((D - 1) / 2)) ^ 2 ≤ D / 2 * Real.Gamma (D / 2) ^ 2 := by
    have h := Gamma_mid_sq_le (by linarith : 0 < D / 2) (by linarith : 0 < D / 2 + 1)
    rw [show (D / 2 + (D / 2 + 1)) / 2 = (D - 1) / 2 + 1 by ring,
      Real.Gamma_add_one hz.ne', Real.Gamma_add_one (by linarith : D / 2 ≠ 0)] at h
    exact h.trans_eq (by ring)
  have hpos : 0 < cd D := by
    unfold cd
    positivity
  have hsq : (cd D * Real.sqrt (2 * Real.pi)) ^ 2 =
      2 / D * (Real.Gamma (D / 2) / Real.Gamma ((D - 1) / 2)) ^ 2 := by
    unfold cd
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have hr : (Real.Gamma (D / 2) / Real.Gamma ((D - 1) / 2)) ^ 2 ≤ (D - 1) / 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact hU
  have hr' : (D - 1) ^ 2 / (2 * D) ≤ (Real.Gamma (D / 2) / Real.Gamma ((D - 1) / 2)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [hL]
  refine ⟨hpos, ?_, ?_⟩
  · have h1 : (1 - 1 / D) ^ 2 ≤ (cd D * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [hsq]
      calc (1 - 1 / D) ^ 2 = 2 / D * ((D - 1) ^ 2 / (2 * D)) := by
            field_simp
        _ ≤ _ := by gcongr
    have h0 : 0 ≤ 1 - 1 / D := by
      rw [sub_nonneg, div_le_one hD0]
      linarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).mp h1
  · have h1 : (cd D * Real.sqrt (2 * Real.pi)) ^ 2 ≤ 1 := by
      rw [hsq]
      calc 2 / D * (Real.Gamma (D / 2) / Real.Gamma ((D - 1) / 2)) ^ 2
          ≤ 2 / D * ((D - 1) / 2) := by gcongr
        _ = 1 - 1 / D := by
            field_simp
        _ ≤ 1 := by
            have : 0 < 1 / D := by positivity
            linarith
    have h0 : 0 ≤ cd D * Real.sqrt (2 * Real.pi) := by positivity
    nlinarith [h1, h0]


/-! ## Pointwise comparison of `q_d` with the Gaussian density -/

theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := Real.add_one_le_exp (-x)
  have hpos : 0 < 1 - x := by linarith
  rw [le_div_iff₀ hpos]
  calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos x).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Upper comparison: `c_d (1 - s²/d)^{(d-3)/2} ≤ e^{9/(2d)} φ(s)`. -/
theorem density_upper {D s : ℝ} (hD : 4 ≤ D) (hs : s ^ 2 < D) :
    cd D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) ≤
      Real.exp (9 / (2 * D)) * (Real.exp (-s ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := by
  have hD0 : 0 < D := by linarith
  have hD3 : 0 < D - 3 := by linarith
  obtain ⟨hcpos, -, hcu⟩ := cd_bounds (by linarith : 2 ≤ D)
  have hx : 0 < 1 - s ^ 2 / D := by
    rw [sub_pos, div_lt_one hD0]
    exact hs
  have hy : 0 < (D - 3) / D := div_pos hD3 hD0
  have hlog : Real.log (1 - s ^ 2 / D) ≤
      ((D - 3) / D - 1) + ((1 - s ^ 2 / D) / ((D - 3) / D) - 1) := by
    have h1 := Real.log_le_sub_one_of_pos hy
    have h2 := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have h3 : Real.log (1 - s ^ 2 / D) =
        Real.log ((D - 3) / D) + Real.log ((1 - s ^ 2 / D) / ((D - 3) / D)) := by
      rw [← Real.log_mul hy.ne' (div_pos hx hy).ne']
      congr 1
      field_simp
    linarith
  have hp : 0 ≤ (D - 3) / 2 := by linarith
  have hpow : (1 - s ^ 2 / D) ^ ((D - 3) / 2) ≤
      Real.exp (9 / (2 * D)) * Real.exp (-s ^ 2 / 2) := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc Real.log (1 - s ^ 2 / D) * ((D - 3) / 2)
        ≤ (((D - 3) / D - 1) + ((1 - s ^ 2 / D) / ((D - 3) / D) - 1)) * ((D - 3) / 2) :=
          mul_le_mul_of_nonneg_right hlog hp
      _ = 9 / (2 * D) + -s ^ 2 / 2 := by
          have := hD3.ne'
          field_simp
          ring
  have hsq : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hcu' : cd D ≤ 1 / Real.sqrt (2 * Real.pi) := by
    rw [le_div_iff₀ hsq]
    exact hcu
  calc cd D * (1 - s ^ 2 / D) ^ ((D - 3) / 2)
      ≤ 1 / Real.sqrt (2 * Real.pi) * (Real.exp (9 / (2 * D)) * Real.exp (-s ^ 2 / 2)) :=
        mul_le_mul hcu' hpow (Real.rpow_nonneg hx.le _) (by positivity)
    _ = _ := by ring

/-- Lower comparison: `(1 - 1/d)(1 - ε) φ(s) ≤ c_d (1 - s²/d)^{(d-3)/2}` when `s⁴ ≤ ε d`. -/
theorem density_lower {D s ε : ℝ} (hD : 4 ≤ D) (hs : s ^ 2 ≤ D / 2) (hε : s ^ 4 ≤ ε * D)
    (hε1 : ε ≤ 1) :
    (1 - 1 / D) * (1 - ε) * (Real.exp (-s ^ 2 / 2) / Real.sqrt (2 * Real.pi)) ≤
      cd D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) := by
  have hD0 : 0 < D := by linarith
  obtain ⟨hcpos, hcl, -⟩ := cd_bounds (by linarith : 2 ≤ D)
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hx : 0 < 1 - s ^ 2 / D := by
    rw [sub_pos, div_lt_one hD0]
    linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hx
  have hp : 0 ≤ (D - 3) / 2 := by linarith
  have hε0 : 0 ≤ ε :=
    nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ s ^ 4).trans hε) hD0
  have hDs : 0 < D - s ^ 2 := by linarith
  have hE : -ε + -s ^ 2 / 2 ≤ (1 - (1 - s ^ 2 / D)⁻¹) * ((D - 3) / 2) := by
    have e : (1 - (1 - s ^ 2 / D)⁻¹) * ((D - 3) / 2) =
        -s ^ 2 / 2 + s ^ 2 * (3 - s ^ 2) / (2 * (D - s ^ 2)) := by
      have := hDs.ne'
      field_simp
      ring
    rw [e]
    have h4 : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    have : -ε ≤ s ^ 2 * (3 - s ^ 2) / (2 * (D - s ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hs)]
    linarith
  have hpow : Real.exp (-ε) * Real.exp (-s ^ 2 / 2) ≤ (1 - s ^ 2 / D) ^ ((D - 3) / 2) := by
    rw [Real.rpow_def_of_pos hx, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    exact hE.trans (mul_le_mul_of_nonneg_right hlog hp)
  have h1 : 1 - ε ≤ Real.exp (-ε) := by
    have := Real.add_one_le_exp (-ε)
    linarith
  have hsq : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hcl' : (1 - 1 / D) / Real.sqrt (2 * Real.pi) ≤ cd D := by
    rw [div_le_iff₀ hsq]
    exact hcl
  calc (1 - 1 / D) * (1 - ε) * (Real.exp (-s ^ 2 / 2) / Real.sqrt (2 * Real.pi))
      = (1 - 1 / D) / Real.sqrt (2 * Real.pi) * ((1 - ε) * Real.exp (-s ^ 2 / 2)) := by ring
    _ ≤ cd D * (Real.exp (-ε) * Real.exp (-s ^ 2 / 2)) :=
        mul_le_mul hcl' (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (mul_nonneg (by linarith) (Real.exp_pos _).le) hcpos.le
    _ ≤ cd D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) := mul_le_mul_of_nonneg_left hpow hcpos.le

/-! ## Mills-type bounds for the tail integral -/

/-- With `v(s) = (1 - s²/d)^{(d-3)/2}` and `I(a) = ∫_a^{√d} v`:
`((d-1)/d) I(a) ≤ (1 - a²/d)^{(d-1)/2} / a ≤ ((d-1)/d + 1/a²) I(a)`. -/
theorem mills {D a : ℝ} (hD : 4 ≤ D) (ha : 0 < a) (haD : a ≤ Real.sqrt D) :
    (D - 1) / D * (∫ s in a..Real.sqrt D, (1 - s ^ 2 / D) ^ ((D - 3) / 2)) ≤
        (1 - a ^ 2 / D) ^ ((D - 1) / 2) / a ∧
      (1 - a ^ 2 / D) ^ ((D - 1) / 2) / a ≤
        ((D - 1) / D + 1 / a ^ 2) * ∫ s in a..Real.sqrt D, (1 - s ^ 2 / D) ^ ((D - 3) / 2) := by
  have hD0 : 0 < D := by linarith
  have hp3 : 0 ≤ (D - 3) / 2 := by linarith
  have hp1 : 1 ≤ (D - 1) / 2 := by linarith
  have hcv : Continuous fun s : ℝ => (1 - s ^ 2 / D) ^ ((D - 3) / 2) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp3
  have hcb : Continuous fun s : ℝ => (1 - s ^ 2 / D) ^ ((D - 1) / 2) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)
  have hderiv : ∀ s ∈ Set.uIcc a (Real.sqrt D),
      HasDerivAt (fun s : ℝ => (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s)
        (-((D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
          (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2)) s := by
    intro s hs
    rw [Set.uIcc_of_le haD] at hs
    have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
    have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / D) (-(2 * s / D)) s := by
      have := (((hasDerivAt_id' s).pow 2).div_const D).const_sub 1
      simpa using this
    have h2 := h1.rpow_const (p := (D - 1) / 2) (Or.inr hp1)
    have h3 := h2.div (hasDerivAt_id' s) hs0.ne'
    have e : (D - 1) / 2 - 1 = (D - 3) / 2 := by ring
    rw [e] at h3
    refine h3.congr_deriv ?_
    field_simp
    ring
  have hcψ : ContinuousOn (fun s : ℝ => (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
      (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2) (Set.uIcc a (Real.sqrt D)) := by
    rw [Set.uIcc_of_le haD]
    refine (continuous_const.mul hcv).continuousOn.add
      (hcb.continuousOn.div (continuous_pow 2).continuousOn fun s hs => ?_)
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hs.1).ne'
  have hψi : IntervalIntegrable (fun s : ℝ => (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
      (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2) volume a (Real.sqrt D) :=
    hcψ.intervalIntegrable
  have hvi : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2 / D) ^ ((D - 3) / 2)) volume a
      (Real.sqrt D) := hcv.intervalIntegrable _ _
  have hftc : ∫ s in a..Real.sqrt D, -((D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
        (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2) =
      (1 - Real.sqrt D ^ 2 / D) ^ ((D - 1) / 2) / Real.sqrt D -
        (1 - a ^ 2 / D) ^ ((D - 1) / 2) / a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hψi.neg
  have hend : (1 - Real.sqrt D ^ 2 / D) ^ ((D - 1) / 2) / Real.sqrt D = 0 := by
    rw [Real.sq_sqrt hD0.le, div_self hD0.ne', sub_self,
      Real.zero_rpow (by linarith : (D - 1) / 2 ≠ 0), zero_div]
  rw [hend, zero_sub, intervalIntegral.integral_neg, neg_inj] at hftc
  have hpt : ∀ s ∈ Set.Icc a (Real.sqrt D),
      (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) ≤
          (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
            (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2 ∧
        (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
            (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2 ≤
          ((D - 1) / D + 1 / a ^ 2) * (1 - s ^ 2 / D) ^ ((D - 3) / 2) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
    have hsD : s ^ 2 ≤ D := by
      calc s ^ 2 ≤ Real.sqrt D ^ 2 := pow_le_pow_left₀ hs0.le hs.2 2
        _ = D := Real.sq_sqrt hD0.le
    have hx0 : 0 ≤ 1 - s ^ 2 / D := by
      rw [sub_nonneg, div_le_one hD0]
      exact hsD
    have hx1 : 1 - s ^ 2 / D ≤ 1 := by
      have : 0 ≤ s ^ 2 / D := by positivity
      linarith
    have hv0 : 0 ≤ (1 - s ^ 2 / D) ^ ((D - 3) / 2) := Real.rpow_nonneg hx0 _
    have hb0 : 0 ≤ (1 - s ^ 2 / D) ^ ((D - 1) / 2) := Real.rpow_nonneg hx0 _
    have hbv : (1 - s ^ 2 / D) ^ ((D - 1) / 2) ≤ (1 - s ^ 2 / D) ^ ((D - 3) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 hp3 (by linarith)
    constructor
    · have : 0 ≤ (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2 := by positivity
      linarith
    · have h2 : (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2 ≤
          (1 - s ^ 2 / D) ^ ((D - 3) / 2) / a ^ 2 :=
        div_le_div₀ hv0 hbv (by positivity) (pow_le_pow_left₀ ha.le hs.1 2)
      calc (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
            (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2
          ≤ (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
            (1 - s ^ 2 / D) ^ ((D - 3) / 2) / a ^ 2 := by linarith
        _ = _ := by ring
  have hlow := intervalIntegral.integral_mono_on haD (hvi.const_mul ((D - 1) / D)) hψi
    (fun s hs => (hpt s hs).1)
  have hup := intervalIntegral.integral_mono_on haD hψi
    (hvi.const_mul ((D - 1) / D + 1 / a ^ 2)) (fun s hs => (hpt s hs).2)
  rw [intervalIntegral.integral_const_mul] at hlow hup
  rw [hftc] at hlow hup
  exact ⟨hlow, hup⟩

/-! ## The cap tail as an integral of the latitude density -/

/-- `p_d(a) = 2 c_d ∫_a^{√d} (1 - s²/d)^{(d-3)/2} ds` for `0 < a ≤ √d`. -/
theorem capTail_eq {d : ℕ} (hd : 4 ≤ d) (u : Point d) (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a)
    (haD : a ≤ Real.sqrt d) :
    capTail d u a =
      2 * (cd d * ∫ s in a..Real.sqrt d, (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2)) := by
  have hmap := map_lat_eq d (by omega) u hu
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (d : ℝ) := ⟨_, rfl⟩
  have hD : 4 ≤ D := by
    rw [hDdef]
    exact_mod_cast hd
  have hD0 : 0 < D := by linarith
  have hp3 : 0 < (D - 3) / 2 := by linarith
  obtain ⟨hcpos, -, -⟩ := cd_bounds (by linarith : 2 ≤ D)
  simp only [← hDdef] at haD ⊢
  have hGm : Measurable fun s : ℝ => ENNReal.ofReal (latDensity d s) :=
    ENNReal.measurable_ofReal.comp (measurable_latDensity d)
  have hGeq : ∀ s : ℝ, ENNReal.ofReal (latDensity d s) =
      if |s| < Real.sqrt D then ENNReal.ofReal (cd D * (1 - s ^ 2 / D) ^ ((D - 3) / 2))
      else 0 := by
    intro s
    rw [latDensity_eq, ← hDdef]
    split_ifs <;> simp
  have heven : ∀ s : ℝ,
      ENNReal.ofReal (latDensity d (-s)) = ENNReal.ofReal (latDensity d s) := by
    intro s
    rw [hGeq, hGeq, abs_neg, neg_sq]
  have hS : MeasurableSet {s : ℝ | a ≤ |s|} := measurableSet_le measurable_const measurable_abs
  have h1 : capTail d u a =
      ((volume.withDensity fun s => ENNReal.ofReal (latDensity d s)) {s : ℝ | a ≤ |s|}).toReal := by
    unfold capTail
    rw [← hmap, Measure.map_apply (measurable_lat d u) hS]
    rfl
  have hsplit : {s : ℝ | a ≤ |s|} = Set.Ici a ∪ Set.Iic (-a) := by
    ext s
    show a ≤ |s| ↔ a ≤ s ∨ s ≤ -a
    rw [le_abs, le_neg]
  have hdisj : Disjoint (Set.Ici a) (Set.Iic (-a)) := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    simp only [Set.mem_Ici, Set.mem_Iic] at hs1 hs2
    linarith
  have hneg : ∫⁻ s in Set.Iic (-a), ENNReal.ofReal (latDensity d s) =
      ∫⁻ s in Set.Ici a, ENNReal.ofReal (latDensity d s) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (measurableSet_Ici (a := a)) hGm
    rw [← h]
    have hpre : (Neg.neg ⁻¹' Set.Ici a : Set ℝ) = Set.Iic (-a) := by
      ext s
      simp
    rw [hpre]
    exact setLIntegral_congr_fun measurableSet_Iic fun s _ => (heven s).symm
  have hbase : ∀ s ∈ Set.Icc a (Real.sqrt D), 0 ≤ 1 - s ^ 2 / D := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
    rw [sub_nonneg, div_le_one hD0]
    calc s ^ 2 ≤ Real.sqrt D ^ 2 := pow_le_pow_left₀ hs0.le hs.2 2
      _ = D := Real.sq_sqrt hD0.le
  have hint : IntegrableOn (fun s : ℝ => cd D * (1 - s ^ 2 / D) ^ ((D - 3) / 2))
      (Set.Icc a (Real.sqrt D)) :=
    (Continuous.mul continuous_const
      (Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp3.le)).integrableOn_Icc
  have hInn : 0 ≤ ∫ s in a..Real.sqrt D, (1 - s ^ 2 / D) ^ ((D - 3) / 2) :=
    intervalIntegral.integral_nonneg haD fun s hs => Real.rpow_nonneg (hbase s hs) _
  have hright : ∫⁻ s in Set.Ici a, ENNReal.ofReal (latDensity d s) =
      ENNReal.ofReal (cd D * ∫ s in a..Real.sqrt D, (1 - s ^ 2 / D) ^ ((D - 3) / 2)) := by
    have hdj : Disjoint (Set.Icc a (Real.sqrt D)) (Set.Ioi (Real.sqrt D)) := by
      rw [Set.disjoint_left]
      intro s hs1 hs2
      exact absurd hs1.2 (not_le.mpr hs2)
    have hz : ∫⁻ s in Set.Ioi (Real.sqrt D), ENNReal.ofReal (latDensity d s) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioi fun s hs => ?_
      show ENNReal.ofReal (latDensity d s) = 0
      rw [hGeq, if_neg (not_lt.mpr ((le_of_lt hs).trans (le_abs_self s)))]
    have hI : ∫⁻ s in Set.Icc a (Real.sqrt D), ENNReal.ofReal (latDensity d s) =
        ∫⁻ s in Set.Icc a (Real.sqrt D),
          ENNReal.ofReal (cd D * (1 - s ^ 2 / D) ^ ((D - 3) / 2)) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      show ENNReal.ofReal (latDensity d s) =
        ENNReal.ofReal (cd D * (1 - s ^ 2 / D) ^ ((D - 3) / 2))
      rw [hGeq]
      have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
      rcases hs.2.lt_or_eq with hlt | heq
      · rw [if_pos (by rwa [abs_of_pos hs0])]
      · rw [if_neg (by rw [abs_of_pos hs0, heq]; exact lt_irrefl _), heq, Real.sq_sqrt hD0.le,
          div_self hD0.ne', sub_self, Real.zero_rpow hp3.ne', mul_zero, ENNReal.ofReal_zero]
    rw [← Set.Icc_union_Ioi_eq_Ici haD, lintegral_union measurableSet_Ioi hdj, hz, add_zero, hI,
      ← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
          mul_nonneg hcpos.le (Real.rpow_nonneg (hbase s hs) _)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le haD,
      intervalIntegral.integral_const_mul]
  rw [h1, withDensity_apply _ hS, hsplit, lintegral_union measurableSet_Iic hdisj, hneg, hright,
    ← two_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hcpos.le hInn)]
  simp

/-! ## The four estimates of Lemma 8.5 for `d ≥ 10⁴ t⁴`, `t ≥ 4` -/

theorem latDensity_of_sq_lt (d : ℕ) {s : ℝ} (hs : s ^ 2 < (d : ℝ)) :
    latDensity d s = cd d * (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) := by
  rw [latDensity_eq, if_pos ((Real.lt_sqrt (abs_nonneg s)).mpr (by rwa [sq_abs]))]

theorem phi_nonneg (s : ℝ) : 0 ≤ phi s := by
  unfold phi
  positivity

/-- Items (i) and (ii): comparison of `q_d` with the Gaussian density. -/
theorem latDensity_bounds {t : ℝ} (ht : 4 ≤ t) {d : ℕ} (hdt : 10000 * t ^ 4 ≤ (d : ℝ)) :
    (∀ s, latDensity d s ≤ Real.exp (5 / d) * phi s) ∧
      (∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s ∧ latDensity d s ≤ 1.01 * phi s) := by
  obtain ⟨Dr, hDr⟩ : ∃ Dr : ℝ, Dr = (d : ℝ) := ⟨_, rfl⟩
  have hq_in : ∀ s : ℝ, s ^ 2 < Dr →
      latDensity d s = cd Dr * (1 - s ^ 2 / Dr) ^ ((Dr - 3) / 2) := by
    intro s hs
    rw [hDr] at hs ⊢
    exact latDensity_of_sq_lt d hs
  rw [← hDr] at hdt ⊢
  have ht2 : 16 ≤ t ^ 2 := by nlinarith
  have ht4 : 16 * t ^ 2 ≤ t ^ 4 := by nlinarith
  have hDbig : 2560000 ≤ Dr := by nlinarith
  have hD0 : 0 < Dr := by linarith
  have hD4' : (4 : ℝ) ≤ Dr := by linarith
  constructor
  · intro s
    by_cases hs : s ^ 2 < Dr
    · rw [hq_in s hs]
      refine (density_upper hD4' hs).trans ?_
      unfold phi
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [div_le_div_iff₀ (by positivity) hD0]
      nlinarith
    · rw [latDensity_eq, ← hDr, if_neg]
      · exact mul_nonneg (Real.exp_pos _).le (phi_nonneg s)
      · intro h
        apply hs
        have := (Real.lt_sqrt (abs_nonneg s)).mp h
        rwa [sq_abs] at this
  · intro s hs
    have hs2 : s ^ 2 ≤ 9 * t ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg s) hs 2
      rw [sq_abs] at this
      nlinarith [this]
    have hs2D : s ^ 2 ≤ Dr / 2 := by nlinarith
    have hs4 : s ^ 4 ≤ 81 / 10000 * Dr := by
      have : s ^ 4 ≤ 81 * t ^ 4 := by nlinarith [sq_nonneg s, sq_nonneg t]
      linarith
    have hslt : s ^ 2 < Dr := by linarith
    rw [hq_in s hslt]
    constructor
    · have h := density_lower (ε := 81 / 10000) hD4' hs2D hs4 (by norm_num)
      refine le_trans ?_ h
      unfold phi
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : 1 / Dr ≤ 1 / 2560000 := one_div_le_one_div_of_le (by norm_num) hDbig
      nlinarith
    · refine (density_upper hD4' hslt).trans ?_
      unfold phi
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h9 : 9 / (2 * Dr) ≤ 1 / 200 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc Real.exp (9 / (2 * Dr)) ≤ Real.exp (1 / 200) := Real.exp_le_exp.mpr h9
        _ ≤ 1 / (1 - 1 / 200) := exp_le_inv_one_sub (by norm_num)
        _ ≤ 1.01 := by norm_num

/-- Mills-type comparison of the cap tail with the density at the threshold. -/
theorem capTail_bounds {t : ℝ} (ht : 4 ≤ t) {d : ℕ} (hdt : 10000 * t ^ 4 ≤ (d : ℝ))
    (u : Point d) (hu : ‖u‖ = 1) :
    2 * (15 / 17 * (latDensity d t / t)) ≤ capTail d u t ∧
      capTail d u t ≤ 2 * (latDensity d t / t) := by
  have ht0 : 0 < t := by linarith
  have ht2 : 16 ≤ t ^ 2 := by nlinarith
  have ht4 : 16 * t ^ 2 ≤ t ^ 4 := by nlinarith
  have hDbig : (2560000 : ℝ) ≤ (d : ℝ) := by nlinarith
  have hdnat : 4 ≤ d := by
    have : (4 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have htD : t ^ 2 < (d : ℝ) := by nlinarith
  have hsqrtD : t ≤ Real.sqrt (d : ℝ) := Real.le_sqrt_of_sq_le htD.le
  have hcap := capTail_eq hdnat u hu ht0 hsqrtD
  have hqt := latDensity_of_sq_lt d htD
  obtain ⟨Dr, hDr⟩ : ∃ Dr : ℝ, Dr = (d : ℝ) := ⟨_, rfl⟩
  rw [← hDr] at hcap hqt hsqrtD htD hDbig
  have hD0 : 0 < Dr := by linarith
  have hD4' : (4 : ℝ) ≤ Dr := by linarith
  obtain ⟨hm1, hm2⟩ := mills hD4' ht0 hsqrtD
  have hxt : 0 < 1 - t ^ 2 / Dr := by
    rw [sub_pos, div_lt_one hD0]
    exact htD
  have hb : (1 - t ^ 2 / Dr) ^ ((Dr - 1) / 2) =
      (1 - t ^ 2 / Dr) * (1 - t ^ 2 / Dr) ^ ((Dr - 3) / 2) := by
    rw [show (Dr - 1) / 2 = 1 + (Dr - 3) / 2 by ring, Real.rpow_add hxt, Real.rpow_one]
  obtain ⟨hcpos, -, -⟩ := cd_bounds (by linarith : (2 : ℝ) ≤ Dr)
  rw [hb] at hm1 hm2
  have hv0 : 0 ≤ (1 - t ^ 2 / Dr) ^ ((Dr - 3) / 2) := Real.rpow_nonneg hxt.le _
  have hIu : (∫ s in t..Real.sqrt Dr, (1 - s ^ 2 / Dr) ^ ((Dr - 3) / 2)) ≤
      (1 - t ^ 2 / Dr) ^ ((Dr - 3) / 2) / t := by
    have hpos : 0 < (Dr - 1) / Dr := div_pos (by linarith) hD0
    have h1 : 1 - t ^ 2 / Dr ≤ (Dr - 1) / Dr := by
      rw [show (Dr - 1) / Dr = 1 - 1 / Dr by field_simp]
      have : 1 / Dr ≤ t ^ 2 / Dr := div_le_div_of_nonneg_right (by linarith) hD0.le
      linarith
    refine le_of_mul_le_mul_left (hm1.trans ?_) hpos
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right h1 (div_nonneg hv0 ht0.le)
  have hIl : 15 / 17 * ((1 - t ^ 2 / Dr) ^ ((Dr - 3) / 2) / t) ≤
      ∫ s in t..Real.sqrt Dr, (1 - s ^ 2 / Dr) ^ ((Dr - 3) / 2) := by
    have hc1 : (Dr - 1) / Dr + 1 / t ^ 2 ≤ 17 / 16 := by
      have h1 : (Dr - 1) / Dr ≤ 1 := by
        rw [div_le_one hD0]
        linarith
      have h2 : 1 / t ^ 2 ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) ht2
      linarith
    have hc0 : 0 < (Dr - 1) / Dr + 1 / t ^ 2 := by
      have : 0 < (Dr - 1) / Dr := div_pos (by linarith) hD0
      positivity
    have hI0 : 0 ≤ ∫ s in t..Real.sqrt Dr, (1 - s ^ 2 / Dr) ^ ((Dr - 3) / 2) := by
      refine nonneg_of_mul_nonneg_right (le_trans ?_ hm2) hc0
      exact div_nonneg (mul_nonneg hxt.le hv0) ht0.le
    have h3 : 15 / 16 ≤ 1 - t ^ 2 / Dr := by
      have : t ^ 2 / Dr ≤ 1 / 16 := by
        rw [div_le_div_iff₀ hD0 (by norm_num)]
        nlinarith
      linarith
    have h4 : 15 / 16 * ((1 - t ^ 2 / Dr) ^ ((Dr - 3) / 2) / t) ≤
        17 / 16 * ∫ s in t..Real.sqrt Dr, (1 - s ^ 2 / Dr) ^ ((Dr - 3) / 2) := by
      calc 15 / 16 * ((1 - t ^ 2 / Dr) ^ ((Dr - 3) / 2) / t)
          ≤ (1 - t ^ 2 / Dr) * ((1 - t ^ 2 / Dr) ^ ((Dr - 3) / 2) / t) :=
            mul_le_mul_of_nonneg_right h3 (div_nonneg hv0 ht0.le)
        _ = (1 - t ^ 2 / Dr) * (1 - t ^ 2 / Dr) ^ ((Dr - 3) / 2) / t := by rw [mul_div_assoc]
        _ ≤ ((Dr - 1) / Dr + 1 / t ^ 2) *
            ∫ s in t..Real.sqrt Dr, (1 - s ^ 2 / Dr) ^ ((Dr - 3) / 2) := hm2
        _ ≤ 17 / 16 * ∫ s in t..Real.sqrt Dr, (1 - s ^ 2 / Dr) ^ ((Dr - 3) / 2) :=
            mul_le_mul_of_nonneg_right hc1 hI0
    linarith
  rw [hcap, hqt, mul_div_assoc]
  constructor
  · have h6 := mul_le_mul_of_nonneg_left hIl hcpos.le
    linarith
  · have h6 := mul_le_mul_of_nonneg_left hIu hcpos.le
    linarith

/-- The mass of the thin shell `t - 10⁻³/t ≤ |s| < t`. -/
theorem capTail_shift {t : ℝ} (ht : 4 ≤ t) {d : ℕ} (hdt : 10000 * t ^ 4 ≤ (d : ℝ))
    (u : Point d) (hu : ‖u‖ = 1) :
    capTail d u (t - 1 / 1000 / t) ≤
      capTail d u t + 2 * (1 / 1000 / t * (101 / 100 * (1000 / 999 * phi t))) := by
  have hii := (latDensity_bounds ht hdt).2
  have ht0 : 0 < t := by linarith
  have ht2 : 16 ≤ t ^ 2 := by nlinarith
  have ht4 : 16 * t ^ 2 ≤ t ^ 4 := by nlinarith
  have hDbig : (2560000 : ℝ) ≤ (d : ℝ) := by nlinarith
  have hdnat : 4 ≤ d := by
    have : (4 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have htD : t ^ 2 < (d : ℝ) := by nlinarith
  have hsqrtD : t ≤ Real.sqrt (d : ℝ) := Real.le_sqrt_of_sq_le htD.le
  have hw0 : 0 < 1 / 1000 / t := by positivity
  have hw1 : 1 / 1000 / t ≤ 1 := by
    rw [div_le_one ht0]
    linarith
  have ha0 : 0 < t - 1 / 1000 / t := by linarith
  have haD : t - 1 / 1000 / t ≤ Real.sqrt (d : ℝ) := by linarith
  have hcap := capTail_eq hdnat u hu ht0 hsqrtD
  have hcap' := capTail_eq hdnat u hu ha0 haD
  have hq_in : ∀ s : ℝ, s ^ 2 < (d : ℝ) →
      latDensity d s = cd d * (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) :=
    fun s hs => latDensity_of_sq_lt d hs
  obtain ⟨Dr, hDr⟩ : ∃ Dr : ℝ, Dr = (d : ℝ) := ⟨_, rfl⟩
  rw [← hDr] at hcap hcap' htD hDbig
  simp only [← hDr] at hq_in
  have hcv : Continuous fun s : ℝ => (1 - s ^ 2 / Dr) ^ ((Dr - 3) / 2) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcv.intervalIntegrable (μ := volume) (t - 1 / 1000 / t) t)
    (hcv.intervalIntegrable (μ := volume) t (Real.sqrt Dr))
  rw [hcap', hcap, ← hadd, mul_add, mul_add]
  have hshell : cd Dr * ∫ s in (t - 1 / 1000 / t)..t, (1 - s ^ 2 / Dr) ^ ((Dr - 3) / 2) ≤
      1 / 1000 / t * (101 / 100 * (1000 / 999 * phi t)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hmono := intervalIntegral.integral_mono_on (by linarith : t - 1 / 1000 / t ≤ t)
      ((hcv.const_mul (cd Dr)).intervalIntegrable (μ := volume) (t - 1 / 1000 / t) t)
      (intervalIntegrable_const (μ := volume) (c := 101 / 100 * (1000 / 999 * phi t)))
      (fun s hs => ?_)
    · rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      refine hmono.trans (le_of_eq ?_)
      ring
    · have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
      have hs2 : s ^ 2 < Dr := by
        have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0.le hs.2 2
        linarith
      have hsu := (hii s (by rw [abs_of_pos hs0]; linarith [hs.2])).2
      rw [hq_in s hs2] at hsu
      have hφ : phi s ≤ 1000 / 999 * phi t := by
        unfold phi
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hexp : -s ^ 2 / 2 ≤ 1 / 1000 + -t ^ 2 / 2 := by
          have h1 : (t - 1 / 1000 / t) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ha0.le hs.1 2
          have h2 : (t - 1 / 1000 / t) ^ 2 = t ^ 2 - 2 / 1000 + (1 / 1000 / t) ^ 2 := by
            field_simp
            ring
          have h3 : 0 ≤ (1 / 1000 / t) ^ 2 := sq_nonneg _
          linarith
        calc Real.exp (-s ^ 2 / 2) ≤ Real.exp (1 / 1000 + -t ^ 2 / 2) := Real.exp_le_exp.mpr hexp
          _ = Real.exp (1 / 1000) * Real.exp (-t ^ 2 / 2) := Real.exp_add _ _
          _ ≤ 1000 / 999 * Real.exp (-t ^ 2 / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact (exp_le_inv_one_sub (by norm_num)).trans (by norm_num)
      linarith [hsu, hφ]
  linarith [hshell]

end SampQueryLB.LSISampling.LatitudeLaw


open SampQueryLB.LSISampling SampQueryLB.LSISampling.LatitudeLaw

theorem solution :
    ∃ D : ℝ, 0 < D ∧ ∃ cm : ℝ, 0 < cm ∧ ∃ cp : ℝ, 0 < cp ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        (gamma0 d).map (lat d u) = volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)) ∧
        (∀ s, latDensity d s ≤ Real.exp (5 / d) * phi s) ∧
        (∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s ∧ latDensity d s ≤ 1.01 * phi s) ∧
        (cm * (Real.exp (-t ^ 2 / 2) / t) ≤ capTail d u t ∧
          capTail d u t ≤ cp * (Real.exp (-t ^ 2 / 2) / t)) ∧
        capTail d u (t - capWidth t) ≤ 1.002 * capTail d u t := by
  have hsπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
  refine ⟨10000, by norm_num, 2 * (15 / 17) * (99 / 100) / Real.sqrt (2 * Real.pi), by positivity,
    2 * (101 / 100) / Real.sqrt (2 * Real.pi), by positivity, ?_⟩
  intro t ht d hdt u hu
  have ht0 : 0 < t := by linarith
  have hd2 : 2 ≤ d := by
    have h1 : (2 : ℝ) ≤ (d : ℝ) := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht 4]
    exact_mod_cast h1
  obtain ⟨hi, hii⟩ := latDensity_bounds ht hdt
  obtain ⟨hql, hqu⟩ := hii t (by rw [abs_of_pos ht0]; linarith)
  obtain ⟨hTl, hTu⟩ := capTail_bounds ht hdt u hu
  have hshift := capTail_shift ht hdt u hu
  have hY : Real.exp (-t ^ 2 / 2) / t = Real.sqrt (2 * Real.pi) * (phi t / t) := by
    unfold phi
    field_simp
  have hZ0 : 0 ≤ phi t / t := div_nonneg (phi_nonneg t) ht0.le
  have hqlt : 99 / 100 * (phi t / t) ≤ latDensity d t / t := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hql]) ht0.le
  have hqut : latDensity d t / t ≤ 101 / 100 * (phi t / t) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hqu]) ht0.le
  have e1 : 2 * (15 / 17) * (99 / 100) / Real.sqrt (2 * Real.pi) *
      (Real.sqrt (2 * Real.pi) * (phi t / t)) = 2 * (15 / 17 * (99 / 100 * (phi t / t))) := by
    field_simp
  have e2 : 2 * (101 / 100) / Real.sqrt (2 * Real.pi) *
      (Real.sqrt (2 * Real.pi) * (phi t / t)) = 2 * (101 / 100 * (phi t / t)) := by
    field_simp
  have hsh : 1 / 1000 / t * (101 / 100 * (1000 / 999 * phi t)) = 101 / 99900 * (phi t / t) := by
    field_simp
    ring
  refine ⟨map_lat_eq d hd2 u hu, hi, hii, ⟨?_, ?_⟩, ?_⟩
  · rw [hY, e1]
    linarith
  · rw [hY, e2]
    linarith
  · have hw : capWidth t = 1 / 1000 / t := rfl
    rw [hw]
    rw [hsh] at hshift
    norm_num
    linarith
