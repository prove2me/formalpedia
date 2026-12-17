-- Prove2me | Theorems.hex_40.hex_8a.Thm_GlobalTheory_MixDens_NormalCoord_norm_diag_prod_eq_jacDens
-- name    : GlobalTheory.MixDens.NormalCoord.norm_diag_prod_eq_jacDens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:38:06.140394+00:00
-- url     : https://prove2.me/theorems/408a6225-43b0-5c77-82eb-5449081bfb6a
-- title:
--   Normal Coord: norm diag prod eq jac Dens
-- statement:
--   The Normal Coord construction uses the norm diag prod eq jac Dens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityHermitianMetrics.lean#L161-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacobianDensityHermitianMetrics.lean#L161-L165

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernOneEqNegDdcLogDet
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_29.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LminorMapConj
import Definitions.hex_ca.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityUnipotentProductStatement
import Definitions.hex_99.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTriangularConjugateEqDiagonalRatioStatement
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarLogDetSubmatrixCurvatureStatement
import Definitions.hex_1c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionTraceSubmatrixConnectionStatement
import Definitions.hex_ff.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalEntryConjugateStatement
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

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
open GlobalTheory GlobalTheory.MixDens GlobalTheory.MixDens.NormalCoord
variable {m : ℕ}

theorem GlobalTheory.MixDens.NormalCoord.norm_diag_prod_eq_jacDens {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (hG : G.PosDef) (n : Low m → ℂ)
    (T : Matrix (Fin m) (Fin m) ℂ) (hT : ∀ a c : Fin m, c < a → T a c = 0)
    (h1 : chg T (chg (uni n) G) = 1) :
    ∏ s : Low m, ‖T s.1.2 s.1.2 / T s.1.1 s.1.1‖ ^ 2 = jacDens G n := by sorry
