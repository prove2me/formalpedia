-- Prove2me | Theorems.hex_28.hex_38.Thm_Noba2018_Periodic_Bridges_scaleDoubleZeroJets
-- name    : Noba2018.Periodic.Bridges.scaleDoubleZeroJets
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:52.166188+00:00
-- url     : https://prove2.me/theorems/28384804-7f7a-5768-8748-0fab527a2672
-- title:
--   Scale Double Primitive at the Origin
-- statement:
--   The double scale primitive and its slope both vanish at zero; if the scale has no jump at the origin, the second derivative vanishes there too.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Set Filter Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.scaleDoubleZeroJets (V : ℝ → ℝ)
    (hNeg : ∀ t < 0, V t = 0) (hn : ∀ t ≥ 0, 0 ≤ V t)
    (hC : ContinuousOn V (Ici 0)) (hm : MonotoneOn V (Ici 0)) :
    (∀ t ≤ 0, Wdouble V t = 0) ∧ deriv (Wdouble V) 0 = 0 ∧
    (V 0 = 0 → iteratedDeriv 2 (Wdouble V) 0 = 0) := by sorry
