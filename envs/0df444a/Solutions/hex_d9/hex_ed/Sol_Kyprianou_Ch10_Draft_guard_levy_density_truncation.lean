-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_levy_density_truncation
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T05:56:45.713968+00:00
-- url     : https://prove2.me/submissions/06b10a46-ab99-476a-addd-8b2f8fa807a7

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
        (x t : Kyprianou.Ch10.Time) (ω : Ω),
        ¬((t : Kyprianou.Ch10.Mass) < Kyprianou.Ch10.Levy.firstStrictNegative X.path ω) →
        Kyprianou.Ch10.StageDConditioning.levyDensity X x t ω = 0 := by
  intro Ω m X x t ω h
  simp [Kyprianou.Ch10.StageDConditioning.levyDensity, h]
