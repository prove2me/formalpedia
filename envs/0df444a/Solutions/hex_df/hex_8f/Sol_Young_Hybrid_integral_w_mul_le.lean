-- Prove2me | solution 1 for Young.Hybrid.integral_w_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:50:58.643519+00:00
-- url     : https://prove2.me/submissions/829dfcaa-2272-4397-9e75-6bca7c9e1b55

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_9d.hex_47.Thm_Young_Hybrid_YWeight_continuous
import Theorems.hex_1f.hex_ce.Thm_Young_Hybrid_integrableOn_dyadic
import Theorems.hex_a4.hex_9c.Thm_Young_Hybrid_measurableSet_dyadic
import Theorems.hex_d0.hex_de.Thm_Young_Hybrid_w_abs_div_eq_zero
import Mathlib

/-!
# Bilinear orthogonality (blueprint, Prop. 5.3, bounding the shifted integral)

Once the `δ`-factor is separated (`DeltaSep`), each piece of the shifted integral `S'_{≤Y}` is a
bilinear form `Σ_{x, y} 1[orth] A_x \bar{B_y} W(log(x₁y₂/(y₁x₂)))` with coefficients `A` and `B`
that depend on one pair each. This file turns such a form back into sums of `|Σ A λ|²`:

* `sum_lam1_bilin`: polarized orthogonality,
  `Σ_{ψ mod m} (Σ A λ_{ψ,t}) \bar{(Σ B λ_{ψ,t})} = φ(m) Σ_{x, y} 1[orth] A_x \bar B_y e^{itL}`.
* `norm_orth_bilin_le`: hence `φ(m) |Σ 1[orth] A \bar B e^{itL}| ≤ ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `integral_w_mul_le`: the weight `w(|t|/T)` lives on `T/4 < |t| < 2T`, which is covered by the
  three dyadic ranges of heights `T/2`, `T` and `2T`.
* `norm_orth_wHat_le`: the `t`-integrated form, `φ(m) |Σ 1[orth] A \bar B W| ≤ B_w Σ_{U} ∫_U G`
  with `G = ½ Σ_ψ (|Σ Aλ|² + |Σ Bλ|²)`.
* `lam1_twist`: a primitive `χ` absorbed into the coefficients turns `λ_ψ` into `λ_{χψ}`, the
  form summed in `youngSum`.
* `norm_family_le`: summed over the primitive `χ` of modulus `q ∈ moduli R ℓ`, with weights
  `|κ_q| ≤ K`, the bilinear forms are at most `K B_w Σ_{U ∈ {T/2, T, 2T}} ½(Δ-form of A +
  Δ-form of A')` at `(R, ℓ, U, N)`. This is the Cauchy–Schwarz step of Prop. 5.3: no gcd
  parametrisation is needed.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid





























end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- `∫ w(|t|/T) G ≤ B (∫_{dyadic T/2} G + ∫_{dyadic T} G + ∫_{dyadic 2T} G)` for `G ≥ 0`,
when `w ≤ B`. -/
theorem solution (w : YWeight) {T B : ℝ} (hT : 0 < T) (hB : ∀ x, w.w x ≤ B)
    {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t) :
    ∫ t, w.w (|t| / T) * G t ≤
      B * ((∫ t in dyadic (T / 2), G t) + (∫ t in dyadic T, G t) +
        ∫ t in dyadic (2 * T), G t) := by
  have hB0 : 0 ≤ B := (w.nonneg 0).trans (hB 0)
  have hI : ∀ U, Integrable ((dyadic U).indicator G) := fun U ↦
    (integrable_indicator_iff (measurableSet_dyadic U)).2 (integrableOn_dyadic hG U)
  have hL : Integrable fun t ↦ w.w (|t| / T) * G t := by
    refine ((w.continuous.comp (continuous_abs.div_const T)).mul hG).integrable_of_hasCompactSupport
      ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T)) (b := 2 * T)) fun t ht ↦ ?_
    have h : 2 * T ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h' | h'
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [w_abs_div_eq_zero w hT h]
  have e : (∫ t in dyadic (T / 2), G t) + (∫ t in dyadic T, G t) + (∫ t in dyadic (2 * T), G t) =
      ∫ t, ((dyadic (T / 2)).indicator G t + (dyadic T).indicator G t +
        (dyadic (2 * T)).indicator G t) := by
    have h1 := integral_add (hI (T / 2)) (hI T)
    have h2 := integral_add (f := fun t ↦ (dyadic (T / 2)).indicator G t + (dyadic T).indicator G t)
      ((hI (T / 2)).add (hI T)) (hI (2 * T))
    beta_reduce at h2
    rw [h2, h1, integral_indicator (measurableSet_dyadic _),
      integral_indicator (measurableSet_dyadic _), integral_indicator (measurableSet_dyadic _)]
  rw [e, ← integral_const_mul]
  refine integral_mono hL ((((hI _).add (hI _)).add (hI _)).const_mul B) fun t ↦ ?_
  have hi : ∀ U, 0 ≤ (dyadic U).indicator G t := fun U ↦ Set.indicator_nonneg (fun t _ ↦ hG0 t) t
  by_cases hw : w.w (|t| / T) = 0
  · rw [hw, zero_mul]; exact mul_nonneg hB0 (add_nonneg (add_nonneg (hi _) (hi _)) (hi _))
  obtain ⟨h1, h2⟩ := w.supp _ hw
  rw [lt_div_iff₀ hT] at h1
  rw [div_lt_iff₀ hT] at h2
  have hle : w.w (|t| / T) * G t ≤ B * G t := mul_le_mul_of_nonneg_right (hB _) (hG0 t)
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hB0)
  rcases le_total |t| (T / 2) with h3 | h3
  · have : t ∈ dyadic (T / 2) := ⟨by linarith, h3⟩
    rw [Set.indicator_of_mem this]; linarith [hi T, hi (2 * T)]
  rcases le_total |t| T with h4 | h4
  · have : t ∈ dyadic T := ⟨h3, h4⟩
    rw [Set.indicator_of_mem this]; linarith [hi (T / 2), hi (2 * T)]
  · have : t ∈ dyadic (2 * T) := ⟨by linarith, h2.le⟩
    rw [Set.indicator_of_mem this]; linarith [hi T, hi (T / 2)]
