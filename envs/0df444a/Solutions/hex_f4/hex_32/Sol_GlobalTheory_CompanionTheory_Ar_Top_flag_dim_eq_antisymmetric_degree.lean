-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.flag_dim_eq_antisymmetric_degree
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:16.601708+00:00
-- url     : https://prove2.me/submissions/e3c4e452-0461-4705-a4c6-714ffe10e06c

import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements

set_option autoImplicit false

theorem solution (Ψ : Type) [Fintype Ψ] (N : ℕ) :
    GlobalTheory.CompanionTheory.Ar.Top.dimFl Ψ N =
      GroundTheory.Heights₂.Heights.antisymDegree Ψ N := by
  simp only [GlobalTheory.CompanionTheory.Ar.Top.dimFl,
    GroundTheory.Heights₂.Heights.antisymDegree, Nat.choose_two_right]
