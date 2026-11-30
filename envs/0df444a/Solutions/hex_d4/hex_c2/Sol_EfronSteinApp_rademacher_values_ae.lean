-- Prove2me | solution 1 for EfronSteinApp.rademacher_values_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:40.479811+00:00
-- url     : https://prove2.me/submissions/37ad7ba4-ede2-48cb-b16a-11d69571f5a6

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
namespace EfronSteinApp
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : Ω → ℝ} (hε : IsRademacher P ε) :
    ∀ᵐ ω ∂P, ε ω = 1 ∨ ε ω = -1 := by
  unfold IsRademacher at hε
  -- rademacherMeasure is supported on {-1, 1}
  have hsupp : ∀ᵐ x ∂rademacherMeasure, x = 1 ∨ x = -1 := by
    simp only [rademacherMeasure]
    rw [ae_add_measure_iff]
    have hmeas : MeasurableSet {x : ℝ | x = 1 ∨ x = -1} := by measurability
    constructor <;> {
      have hhalf : (1 / 2 : ℝ≥0∞) ≠ 0 := by
        exact ne_of_gt <| ENNReal.half_pos (by simp)
      rw [Measure.ae_ennreal_smul_measure_iff hhalf]
      rw [ae_dirac_iff hmeas]
      simp
    }
  rw [← hε] at hsupp
  -- ε is measurable since map ε P = rademacherMeasure ≠ 0
  have hmeas' : AEMeasurable ε P := by
    apply AEMeasurable.of_map_ne_zero
    rw [hε]
    exact IsProbabilityMeasure.ne_zero rademacherMeasure
  exact ae_of_ae_map hmeas' hsupp
end EfronSteinApp
