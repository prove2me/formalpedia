-- Prove2me | Theorems.hex_41.hex_bf.Thm_LateralTheory_E_LineChartPf_tensor_C
-- name    : LateralTheory.E.LineChartPf.tensor_C
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:01.814766+00:00
-- url     : https://prove2.me/theorems/41bf0faf-0651-5b2d-a23d-6e36b9415359
-- title:
--   Line Chart Pf: tensor C
-- statement:
--   The Line Chart Pf construction uses the tensor C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineChartPf.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineChartPf.lean#L40-L43

import Definitions.hex_10.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleEmbedding_EmbedOfLines
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_c0.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_LineChartPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.LineChartPf
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.E.LineChartPf.tensor_C (R : Type) [CommRing R] (a : R) :
    (polyEquivTensor ℤ R).symm (a ⊗ₜ[ℤ] (1 : Polynomial ℤ)) = Polynomial.C a := by sorry
