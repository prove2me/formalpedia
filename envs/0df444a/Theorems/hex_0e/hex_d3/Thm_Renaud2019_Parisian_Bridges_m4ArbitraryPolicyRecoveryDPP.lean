-- Prove2me | Theorems.hex_0e.hex_d3.Thm_Renaud2019_Parisian_Bridges_m4ArbitraryPolicyRecoveryDPP
-- name    : Renaud2019.Parisian.Bridges.m4ArbitraryPolicyRecoveryDPP
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:05:07.806637+00:00
-- url     : https://prove2.me/theorems/0ed382c6-790f-509d-8ec6-8a604bc20734
-- title:
--   Arbitrary policy recovery dpp
-- statement:
--   Dynamic programming at strict recovery for the full, arbitrary-policy Parisian value. Grids are used only to justify passage to the supremum; the value is not restricted to Markov or deterministic controls.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Dynamic programming at strict recovery for the full, arbitrary-policy
Parisian value. Grids are used only to justify passage to the supremum;
the value is not restricted to Markov or deterministic controls. -/

theorem Renaud2019.Parisian.Bridges.m4ArbitraryPolicyRecoveryDPP {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hZero : killedUpValue L p q 0 0 = 1) :
    ∀ x ≤ 0, optimalValue L p q x =
      killedUpValue L p q x 0 * optimalValue L p q 0 := by sorry
