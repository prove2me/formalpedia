-- Prove2me | Theorems.hex_33.hex_46.Thm_GlobalTheory_BigCell_NormalCoord_sesq_zero_right
-- name    : GlobalTheory.BigCell.NormalCoord.sesq_zero_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:16:01.550861+00:00
-- url     : https://prove2.me/theorems/3346d883-9550-5d65-8bea-cba406ceb6b6
-- title:
--   Normal Coord: sesq zero right
-- statement:
--   The Normal Coord construction uses the sesq zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJacobianBlockDecomposition.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJacobianBlockDecomposition.lean#L63-L65

import Mathlib
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJacobianBlockDecomposition
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigCell GlobalTheory.BigCell.NormalCoord
open GlobalTheory.MixDens.NormalCoord
variable {E M : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.BigCell.NormalCoord.sesq_zero_right {F : E → E → M} (hF : IsSesq F) (x : E) : F x 0 = 0 := by sorry
