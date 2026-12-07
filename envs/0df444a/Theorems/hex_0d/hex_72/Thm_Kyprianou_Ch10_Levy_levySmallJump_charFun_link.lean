-- Prove2me | Theorems.hex_0d.hex_72.Thm_Kyprianou_Ch10_Levy_levySmallJump_charFun_link
-- name    : Kyprianou.Ch10.Levy.levySmallJump_charFun_link
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T07:15:37.707484+00:00
-- url     : https://prove2.me/theorems/0d72338f-e11e-526d-8d14-8036875d0be3
-- title:
--   Law-level link: Corrected Xsmall and the compensated small-jump integral share the small-jump characteristic function
-- statement:
--   Let Xsmall be a process whose characteristic function is exp(t times the compensated small-jump exponent over (-1,1)) for a Levy measure nu (the small-jump clause exported by the Corrected Levy-Ito decomposition), and let levyCompensatedSmallJump be the L^2 compensated Poisson integral of the small-jump test function for the same Levy measure nu under a Poisson point family. Then for every t >= 0 and xi, the law of Xsmall t and the law of the compensated small-jump integral at time t have the same characteristic function, both equal to exp(t times the integral over (-1,1) of (e^{i xi x} - 1 - i xi x) dnu). This is the law-level link between the Corrected decomposition's small-jump component and the LeanLevy point-family small-jump object, the stepping stone from the charFun identity to the jump-measure identification in the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 10 Phase 1 step L3a (SCOPE.md section 2 Part (2) L3a), Levy-Khintchine existence.

import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_1b.hex_6e.Def_LeanLevy_Probability_Poisson
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.levySmallJump_charFun_link
    {Ω : Type} [MeasurableSpace Ω] {Ω₀ : Type} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ProbabilityTheory.IsLevyMeasure ν)
    {K : ℕ → Ω → ℕ} {X : ℕ → ℕ → Ω → ℝ × ℝ}
    (hd : ProbabilityTheory.IsPoissonPointFamily K X ((volume : Measure ℝ).prod ν) μ)
    {Xsmall : ℝ≥0 → Ω₀ → ℝ}
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (Xsmall t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          ∫ x in Set.Ioo (-1 : ℝ) 1,
            ProbabilityTheory.levyCompensatedIntegrand ξ x ∂ν)) :
    ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (Xsmall t)) ξ =
        charFun (μ.map ⇑(ProbabilityTheory.levyCompensatedSmallJump hd hν (t : ℝ))) ξ ∧
      charFun (μ.map ⇑(ProbabilityTheory.levyCompensatedSmallJump hd hν (t : ℝ))) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          ∫ x in Set.Ioo (-1 : ℝ) 1,
            ProbabilityTheory.levyCompensatedIntegrand ξ x ∂ν) := by
  sorry
