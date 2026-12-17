-- Prove2me | Theorems.hex_20.hex_fb.Thm_GlobalTheory_PointFormSign_TopPos_sqPoly_apply
-- name    : GlobalTheory.PointFormSign.TopPos.sqPoly_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:22:20.815129+00:00
-- url     : https://prove2.me/theorems/20fbd4c3-2362-53d8-b6d6-069bcf5f5cd8
-- title:
--   Top Pos: sq Poly apply
-- statement:
--   The Top Pos construction uses the sq Poly apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffProdDetHermitianSquarePowNonne.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffProdDetHermitianSquarePowNonne.lean#L81-L88

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
import Definitions.hex_d9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffProdDetHermitianSquarePowNonne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
open GlobalTheory GlobalTheory.PointFormSign GlobalTheory.PointFormSign.TopPos
open GlobalTheory.GoodMetric.LinSubst
variable {n : ℕ}

theorem GlobalTheory.PointFormSign.TopPos.sqPoly_apply {m r : ℕ} (T : V n →ₗ[ℂ] Matrix (Fin m) (Fin r) ℂ) (i j : Fin m) :
    sqPoly T i j = ∑ k, pairForm (fun a => T (coordVec a) i k) (fun a => T (coordVec a) j k) := by sorry
