-- Prove2me | Theorems.hex_3c.hex_99.Thm_Renaud2019_Parisian_Bridges_m4AffordableRecordWitness
-- name    : Renaud2019.Parisian.Bridges.m4AffordableRecordWitness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T01:08:16.203544+00:00
-- url     : https://prove2.me/theorems/3c99a9d4-52c5-55a8-8cbd-041b88ddf36e
-- title:
--   Every already-paid level has an affordable witness
-- statement:
--   The first atom to cross a level is funded. Otherwise positive Stieltjes mass after the crossing must occur at some nonnegative controlled reserve.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_a4.hex_be.Thm_LoeffenRenaud2010_Bridges_actual_dividend_stieltjes_cell_mass
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- If a funded policy has paid above a level by time t, that level was
affordable no later than t. The witness has both strictly larger raw reserve
and strictly larger right-continuous cumulative paid amount. -/

theorem Renaud2019.Parisian.Bridges.m4AffordableRecordWitness {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) (ω : Ω)
    (y : ℝ) (hy : 0 ≤ y) (t : ℝ≥0) (ht : y < rightLimit D t ω) :
    ∃ s ≤ t, y < x+L.X s ω ∧ y < rightLimit D s ω := by sorry
