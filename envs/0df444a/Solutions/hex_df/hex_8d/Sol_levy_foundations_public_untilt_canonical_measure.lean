-- Prove2me | solution 1 for levy_foundations_public_untilt_canonical_measure
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T06:06:32.008498+00:00
-- url     : https://prove2.me/submissions/aa11be7e-f78c-427d-ac18-28275b4dcafb

import Mathlib.Probability.Independence.CharacteristicFunction
import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
import Theorems.hex_fa.hex_51.Thm_levy_foundations_public_finite_measure_untilting

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (S : ProbabilityTheory.ConvolutionSemigroup)
    (η : Measure ℝ) (hη : IsFiniteMeasure η)
    (t_seq : ℕ → {t : ℝ // 0 < t})
    (ht : Tendsto (fun n => (t_seq n).val) atTop (𝓝 (0 : ℝ)))
    (hconv : ∀ (f : BoundedContinuousFunction ℝ ℝ), f 0 = 0 →
      Tendsto (fun n => ∫ x, f x ∂(S.tiltedScaledMeasure (t_seq n)))
        atTop (𝓝 (∫ x, f x ∂η))) :
    ∃ ν : Measure ℝ, ProbabilityTheory.IsLevyMeasure ν ∧
      ∀ (f : BoundedContinuousFunction ℝ ℝ),
        (∃ r > 0, ∀ x, |x| < r → f x = 0) →
        Tendsto (fun n => (t_seq n).val⁻¹ *
            ∫ x, f x ∂(S.measure (t_seq n) : Measure ℝ))
          atTop (𝓝 (∫ x, f x ∂ν)) := by
  haveI : IsFiniteMeasure η := hη
  -- Untilt `η` to a Lévy measure `ν` via the Proved finite-measure untilting.
  obtain ⟨ν, hν, hν'⟩ := levy_foundations_public_finite_measure_untilting η
  refine ⟨ν, hν, fun f hf => ?_⟩
  obtain ⟨g, hg0, hfg, hint⟩ := hν' f hf
  -- Bridge identity: `t⁻¹ ∫ f ∂μ_t = ∫ g ∂(tilted scaled measure)`,
  -- since `f = min(1, x²) * g` pointwise and the tilted scaled measure is
  -- `t⁻¹ • μ_t` with density `min(1, x²)`.
  have hbridge : ∀ n, (t_seq n).val⁻¹ *
        ∫ x, f x ∂(S.measure (t_seq n) : Measure ℝ)
      = ∫ x, g x ∂(S.tiltedScaledMeasure (t_seq n)) := by
    intro n
    have hmeas : Measurable fun x : ℝ => ENNReal.ofReal (min 1 (x ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.min (measurable_id'.pow_const 2))
    have htop : ∀ᵐ x ∂(S.scaledMeasure (t_seq n)),
        ENNReal.ofReal (min 1 (x ^ 2)) < ⊤ :=
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have htoReal : ∀ x : ℝ,
        (ENNReal.ofReal (min 1 (x ^ 2))).toReal = min 1 (x ^ 2) :=
      fun x => ENNReal.toReal_ofReal (le_min zero_le_one (sq_nonneg x))
    rw [show S.tiltedScaledMeasure (t_seq n)
        = (S.scaledMeasure (t_seq n)).withDensity
            (fun x => ENNReal.ofReal (min 1 (x ^ 2))) from rfl,
      integral_withDensity_eq_integral_toReal_smul hmeas htop,
      show S.scaledMeasure (t_seq n)
        = ENNReal.ofReal (t_seq n).val⁻¹ • (S.measure (t_seq n) : Measure ℝ) from rfl,
      integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt (t_seq n).property))]
    simp_rw [htoReal, smul_eq_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hfg x)
  simp_rw [hbridge, hint]
  exact hconv g hg0
