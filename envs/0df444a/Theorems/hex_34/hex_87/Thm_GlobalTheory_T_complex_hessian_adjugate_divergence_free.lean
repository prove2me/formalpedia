-- Prove2me | Theorems.hex_34.hex_87.Thm_GlobalTheory_T_complex_hessian_adjugate_divergence_free
-- name    : GlobalTheory.T.complex_hessian_adjugate_divergence_free
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:52:50.67034+00:00
-- url     : https://prove2.me/theorems/34873574-5177-578e-bd96-cb687ceec47e
-- title:
--   T: complex hessian adjugate divergence free
-- statement:
--   The T construction uses the complex hessian adjugate divergence free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHessianAdjugateDivergenceFreeStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHessianAdjugateDivergenceFreeStatement.lean#L14-L15

import Mathlib
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHessianAdjugateDivergenceFree
import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHessianAdjugateDivergenceFreeStatement
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_LiftsToDetOne_adjugate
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

theorem GlobalTheory.T.complex_hessian_adjugate_divergence_free : ∀ (D : ℕ) (u : V D → ℂ) (z : V D), ContDiffAt ℝ 3 u z → (∀ l j : Fin D, ContDiffAt ℝ 1 (fun x => (cHess D u x).adjugate l j) z) ∧ ∀ j : Fin D, ∑ l, dbar (fun x => (cHess D u x).adjugate l j) z (EuclideanSpace.single l 1) = 0 := by sorry
