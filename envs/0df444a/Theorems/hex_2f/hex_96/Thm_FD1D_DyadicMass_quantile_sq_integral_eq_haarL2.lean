-- Prove2me | Theorems.hex_2f.hex_96.Thm_FD1D_DyadicMass_quantile_sq_integral_eq_haarL2
-- name    : FD1D.DyadicMass.quantile_sq_integral_eq_haarL2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:34:05.060803+00:00
-- url     : https://prove2.me/theorems/2f960440-8d7a-58a5-b702-754f104a29f9
-- title:
--   Dyadic Mass: quantile sq integral eq haar L2
-- statement:
--   Exact conditional second moment for any dyadic probability mass.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/QuantileSquared.lean#L381-L421
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/QuantileSquared.lean#L381-L421

import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory intervalIntegral
open FD1D.DyadicMass

theorem FD1D.DyadicMass.quantile_sq_integral_eq_haarL2
    {L : ℕ} (q : DyadicMass L) (hq : q.IsProbability) :
    (∫ u in Icc (0 : ℝ) 1, (q.quantile u - u) ^ 2) =
      haarL2 (haarNodeLeft (L := L)) (haarNodeWidth (L := L))
        q.nodeCoefficient := by sorry
