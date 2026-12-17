-- Prove2me | Theorems.hex_1a.hex_48.Thm_GlobalTheory_PointChernRel_chernPoly_reindex
-- name    : GlobalTheory.PointChernRel.chernPoly_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:18:53.282159+00:00
-- url     : https://prove2.me/theorems/1a48ac50-7f7f-5ef7-86e6-987154776f24
-- title:
--   Point Chern Rel: chern Poly reindex
-- statement:
--   The Point Chern Rel construction uses the chern Poly reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityGrassmannRelationOriginZero.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityGrassmannRelationOriginZero.lean#L19-L23

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecMulVecComm
import Definitions.hex_5e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffEqTensorSquareTopCoefficientStatement
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowGrassmannBlockCurvatureSupertraceZeroStatement
import Definitions.hex_d3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyRevMulCharpolyRevEqOneOfTracePowAddEqZerStatement
import Definitions.hex_6d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureInvOneSubConjMulTransposeAtZeroStatement
import Definitions.hex_2d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityGrassmannRelationOriginZero
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AddCoeff_reindex
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open scoped Matrix
open GlobalTheory GlobalTheory.PointChernRel
open GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointChern GlobalTheory.GrassModel MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField

theorem GlobalTheory.PointChernRel.chernPoly_reindex {n m p : ℕ} (h : p = m) (K : ReciprocityTheory.L2DbarEstimates.V n → Matrix (Fin p) (Fin p) ℂ)
    (v : ReciprocityTheory.L2DbarEstimates.V n) (k : ℕ) :
    chernPoly (fun u => Matrix.reindex (finCongr h) (finCongr h) (K u)) v k = chernPoly K v k := by sorry
