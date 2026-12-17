-- Prove2me | Theorems.hex_21.hex_4c.Thm_GlobalTheory_ChernLowDim_det_mul_mul_eq_zero
-- name    : GlobalTheory.ChernLowDim.det_mul_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:13:07.020981+00:00
-- url     : https://prove2.me/theorems/214cb9cd-4a7b-5a02-bc82-71c428f2d7d6
-- title:
--   Chern Low Dim: det mul mul eq zero
-- statement:
--   The Chern Low Dim construction uses the det mul mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormTopPowerPullbackSmallerDimEqZero.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormTopPowerPullbackSmallerDimEqZero.lean#L19-L28

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackChartMetricBlockForm
import Definitions.hex_2d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOffClosedSubset
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_2f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTopPowerPullbackSmallerDimEqZero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernLowDim
open MeasureTheory Set GlobalTheory.ChartGlue GlobalTheory.Points

theorem GlobalTheory.ChernLowDim.det_mul_mul_eq_zero {m n : ℕ} (hmn : m < n) (P : Matrix (Fin n) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin m) (Fin n) ℂ) : (P * K * Q).det = 0 := by sorry
