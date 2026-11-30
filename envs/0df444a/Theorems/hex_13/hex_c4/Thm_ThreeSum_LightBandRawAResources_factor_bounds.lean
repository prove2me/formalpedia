-- Prove2me | Theorems.hex_13.hex_c4.Thm_ThreeSum_LightBandRawAResources_factor_bounds
-- name    : ThreeSum.LightBandRawAResources.factor_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:33:01.05425+00:00
-- url     : https://prove2.me/theorems/13c4933e-35eb-4583-8e11-e88bb7583eb1
-- title:
--   Light Band Raw AResources: factor bounds
-- statement:
--   The Light Band Raw AResources construction uses the factor bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandRawAResourcesScales.lean#L22-L32
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBandRawAResourcesScales.lean#L22-L32

import Definitions.hex_6e.hex_62.Def_Submission_ThreeSum_LightBandRawAResources
import Definitions.hex_a2.hex_95.Def_Submission_ThreeSum_SharedReportingBankResourceBoundsPolynomial
import Definitions.hex_4e.hex_58.Def_Submission_ThreeSum_LightColorParametersCosts
import Definitions.hex_28.hex_af.Def_Submission_ThreeSum_LightBandRawAResourcesScales
set_option autoImplicit false
open ThreeSum ThreeSum.LightBandRawAResources
open Light Scales BandScales StageBounds
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

theorem ThreeSum.LightBandRawAResources.factor_bounds (n : ℕ) :
    1 ≤ base n ∧ n+1 ≤ base n ∧ n^2 ≤ base n ∧
      SharedReportingBankResourceBounds.magnitude n ≤ base n ∧
      SharedReportingBankResourceBounds.magnitude n*n^2 ≤ base n := by sorry
