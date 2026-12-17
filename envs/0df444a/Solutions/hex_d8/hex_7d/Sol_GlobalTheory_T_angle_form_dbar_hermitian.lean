-- Prove2me | solution 1 for GlobalTheory.T.angle_form_dbar_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:23.519117+00:00
-- url     : https://prove2.me/submissions/b9b60148-3613-4c96-9bc7-b13af5f18bcb

import Mathlib
import Definitions.hex_8c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormDbarHermitian
import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_ca.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormDbarHermitianStatement
import Theorems.hex_52.hex_a8.Thm_GlobalTheory_CurveDens_sum_dbar_angleForm_single
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D n : ℕ) (a a' : V D → ℝ) (q : V D → ℂ) (z ξ : V D), ContDiffAt ℝ 2 a z → ContDiffAt ℝ 2 a' z → ContDiffAt ℝ 2 q z → 0 < a z → 0 < a' z → ∑ j, ∑ l, ξ j * dbar (CurveDens.angleForm n a a' q (EuclideanSpace.single j 1)) z (EuclideanSpace.single l 1) * starRingEnd ℂ (ξ l) = dbar (CurveDens.angleForm n a a' q ξ) z ξ := by
  first | exact @GlobalTheory.CurveDens.sum_dbar_angleForm_single | exact GlobalTheory.CurveDens.sum_dbar_angleForm_single | (intros; apply GlobalTheory.CurveDens.sum_dbar_angleForm_single <;> assumption)
end _root_.GlobalTheory.T
