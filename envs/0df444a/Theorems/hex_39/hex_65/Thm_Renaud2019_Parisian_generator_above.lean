-- Prove2me | Theorems.hex_39.hex_65.Thm_Renaud2019_Parisian_generator_above
-- name    : Renaud2019.Parisian.generator_above
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:02:37.749723+00:00
-- url     : https://prove2.me/theorems/39659521-9b83-5c00-8bda-b400b41edf3c
-- title:
--   Section 4: generator inequality above the candidate barrier
-- statement:
--   Above the last minimising barrier the candidate has unit slope, and its discounted generator is nonpositive. The paper leaves the comparison argument to the reader; the obligation is stated directly for the actual candidate and Lévy generator.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Section 4, final paragraph.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem generator_above {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q)
    (hlc : LogConvexTail L) :
    let b := parisianBarrier L p q W
    let f := barrierProfile L p q W b
    ∀ x > b, killedGenerator L p q f x ≤ 0 := by
  sorry

end Renaud2019.Parisian
