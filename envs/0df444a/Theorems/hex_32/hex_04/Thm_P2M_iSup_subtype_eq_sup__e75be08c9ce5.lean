-- Prove2me | Theorems.hex_32.hex_04.Thm_P2M_iSup_subtype_eq_sup__e75be08c9ce5
-- name    : P2M_iSup_subtype_eq_sup__e75be08c9ce5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:06:50.066676+00:00
-- url     : https://prove2.me/theorems/3204f351-71ec-5684-9ce2-b2f3850c07e8
-- title:
--   P2 M i Sup subtype eq sup  e75be08c9ce5: P2 M i Sup subtype eq sup  e75be08c9ce5
-- statement:
--   For a finite nonempty set, the subtype iSup equals sup'.
--       This avoids the issue with biSup and sSup ∅ for ℝ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L773-L786
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean#L773-L786

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
omit [PseudoMetricSpace A]

theorem P2M_iSup_subtype_eq_sup__e75be08c9ce5 {T : Finset A} (hT : T.Nonempty) (f : A → ℝ) :
    ⨆ (t : T), f t = T.sup' hT f := by sorry

alias «iSup_subtype_eq_sup'» := P2M_iSup_subtype_eq_sup__e75be08c9ce5
