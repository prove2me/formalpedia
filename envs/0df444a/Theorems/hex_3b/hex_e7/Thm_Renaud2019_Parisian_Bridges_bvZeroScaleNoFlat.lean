-- Prove2me | Theorems.hex_3b.hex_e7.Thm_Renaud2019_Parisian_Bridges_bvZeroScaleNoFlat
-- name    : Renaud2019.Parisian.Bridges.bvZeroScaleNoFlat
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:15:39.998112+00:00
-- url     : https://prove2.me/theorems/3be701e0-5e17-58b0-a2b2-6aef853ca023
-- title:
--   The general bounded-variation zero-discount scale has no flat tail
-- statement:
--   Positive premium drift and nonzero negative Lévy mass allow the no-flat Volterra theorem, including for atomic and infinite-activity Lévy measures.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_8e.hex_02.Thm_Renaud2019_Parisian_Bridges_bvVolterraAllDiscounts
import Theorems.hex_6b.hex_f4.Thm_Renaud2019_Parisian_Bridges_noFlatOfGapVolterra
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_fe.hex_d1.Thm_AvramDividend_Classical_chat07_bv_negative_jump_min_abs_integrable
import Mathlib.Tactic

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Interval
noncomputable section
set_option autoImplicit false

/-- For nonmonotone bounded-variation risk processes, the exact zero-scale
function has no constant right tail, also with atoms and infinite activity. -/

theorem Renaud2019.Parisian.Bridges.bvZeroScaleNoFlat {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W) (hBV : L.BoundedVariation)
    (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, 0 < L.ψ s) :
    ∀ x ≥ 0, ∃ t, x < t ∧ W x < W t := by sorry
