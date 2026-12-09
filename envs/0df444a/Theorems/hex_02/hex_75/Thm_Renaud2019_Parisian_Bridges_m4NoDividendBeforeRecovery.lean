-- Prove2me | Theorems.hex_02.hex_75.Thm_Renaud2019_Parisian_Bridges_m4NoDividendBeforeRecovery
-- name    : Renaud2019.Parisian.Bridges.m4NoDividendBeforeRecovery
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:45:58.496091+00:00
-- url     : https://prove2.me/theorems/0275aa96-ab35-50ca-8e92-8ada08ffea75
-- title:
--   No dividend before recovery
-- statement:
--   From a nonpositive initial reserve no actual admissible policy pays through the first strict recovery clock, including the contact itself. The controlled and uncontrolled exposure clocks agree up to that point.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_3c.hex_99.Thm_Renaud2019_Parisian_Bridges_m4AffordableRecordWitness
import Theorems.hex_01.hex_44.Thm_AvramDividend_Classical_firstUpcrossing_value_eq_threshold
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- From a nonpositive initial reserve no actual admissible policy pays
through the first strict recovery clock, including the contact itself.
The controlled and uncontrolled exposure clocks agree up to that point. -/

theorem Renaud2019.Parisian.Bridges.m4NoDividendBeforeRecovery {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (hx : x ≤ 0) (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (ω : Ω)
    (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ firstUp L x 0 ω) :
    D t ω = 0 ∧ rightLimit D t ω = 0 ∧
    dividendMeasure D ω (Icc (0:ℝ) (t:ℝ)) = 0 ∧
    negativeOccupation (riskProcess L x D) t ω = negativeOccupation (fun s ξ => x+L.X s ξ) t ω := by sorry
