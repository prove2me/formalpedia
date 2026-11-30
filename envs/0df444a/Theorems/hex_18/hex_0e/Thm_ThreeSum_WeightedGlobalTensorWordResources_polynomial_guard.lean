-- Prove2me | Theorems.hex_18.hex_0e.Thm_ThreeSum_WeightedGlobalTensorWordResources_polynomial_guard
-- name    : ThreeSum.WeightedGlobalTensorWordResources.polynomial_guard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:41:10.66577+00:00
-- url     : https://prove2.me/theorems/180e010e-aa6b-46b9-b0d7-4ab9be19760d
-- title:
--   Weighted Global Tensor Word Resources: polynomial guard
-- statement:
--   The Weighted Global Tensor Word Resources construction uses the polynomial guard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryTensorWordResources.lean#L59-L62
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryTensorWordResources.lean#L59-L62

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_b3.hex_dc.Def_Submission_Weighted_Global_LightTernaryTensorFactoryReady
import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_c1.hex_40.Def_Submission_Weighted_Global_TernaryTensorWordResources
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalTensorWordResources
open LightTernaryPairedPolynomial TernaryPairedColumnEnumeration StageBounds

theorem ThreeSum.WeightedGlobalTensorWordResources.polynomial_guard (K J count V sourceU : ℕ) :
    (polynomial K).coefficient*((V : ℤ)+1)^(polynomial K).degree≤(word K J count V sourceU : ℤ) := by sorry
