-- Prove2me | Theorems.hex_39.hex_0d.Thm_Kyprianou_Ch10_Draft_result_10_2_forward
-- name    : Kyprianou.Ch10.Draft.result_10_2_forward
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T17:11:43.87223+00:00
-- url     : https://prove2.me/theorems/390ddda6-1fa9-5d8f-81be-b4a13da61c2d
-- title:
--   Theorem 10.2, forward Lamperti: a killed spectrally positive Levy process time-changes to a CSBP
-- statement:
--   Forward direction of the Lamperti transformation (Kyprianou (2006), Theorem 10.2). Let $X$ be a spectrally positive Levy process on $\Omega$ with an independent killing time $\mathrm{kill}$ whose killed Laplace exponent is the branching mechanism $T$ (with exponential killing at rate $T.\mathrm{killing}$). Then the Lamperti time change $\mathrm{lampertiForward}\, X\, \mathrm{kill}$ is a continuous-state branching process on the same space: there is a CSBP $Y$ with the branching property, the path Markov property, cadlag paths and identified mechanism $T$, whose one-dimensional laws agree with those of $X$, and whose paths equal $\mathrm{lampertiForward}\, X\, \mathrm{kill}$ almost surely under each $X.\mathrm{law}\, x$ for $x > 0$.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.2 (two-way Lamperti transformation); child isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch10.Draft.result_10_2 (card #2 of mission 18389c6b).

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.result_10_2_forward :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass)
        (T : Mechanism.Parameters),
        Kyprianou.Ch10.StageDPathwise.theorem10_2_forward_pathwise X kill T := by
  sorry
