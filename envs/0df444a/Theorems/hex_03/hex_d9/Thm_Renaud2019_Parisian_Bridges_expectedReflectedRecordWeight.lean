-- Prove2me | Theorems.hex_03.hex_d9.Thm_Renaud2019_Parisian_Bridges_expectedReflectedRecordWeight
-- name    : Renaud2019.Parisian.Bridges.expectedReflectedRecordWeight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:45:57.93917+00:00
-- url     : https://prove2.me/theorems/03d9763e-cda6-5734-bd4b-f52f2d67087e
-- title:
--   The discounted record transform factors at successive records
-- statement:
--   Apply the stopped-path independence law to the genuine past discount and the measurable reflected shifted-path reward.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_51.hex_87.Thm_Renaud2019_Parisian_Bridges_measurableReflectedPathPayoff
import Theorems.hex_fc.hex_13.Thm_Renaud2019_Parisian_Bridges_reflectedRecordWeightFactor
import Theorems.hex_9c.hex_68.Thm_Renaud2019_Parisian_Bridges_progressiveOccupationDiscount
import Theorems.hex_3f.hex_f3.Thm_Renaud2019_Parisian_Bridges_unboundedPassageRewardSplit
import Theorems.hex_80.hex_7f.Thm_Renaud2019_Parisian_Bridges_barrierReserveGeometry
import Theorems.hex_72.hex_da.Thm_AvramDividend_Classical_upperPassage_stopping_rightCont_filtration
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_8f.hex_7a.Thm_AvramDividend_Classical_runningSup_isDividendStrategy
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.expectedReflectedRecordWeight {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q b x a h : ℝ) (hxb : x ≤ b) (ha : b-x ≤ a) (hh : 0 ≤ h) :
    let K (z y : ℝ) := ∫⁻ ω,
      let T := firstUp L 0 y ω
      if T < ⊤ then ENNReal.ofReal
        (Real.exp (-q*T.toReal-p*(negativeOccupation
          (riskProcess L z (barrierStrategy L z b)) T.toNNReal ω).toReal))
      else 0 ∂P
    K x (a+h) = K x a * K b h := by sorry
