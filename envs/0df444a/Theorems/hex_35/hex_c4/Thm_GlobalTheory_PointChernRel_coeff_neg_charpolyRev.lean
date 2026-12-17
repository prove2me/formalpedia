-- Prove2me | Theorems.hex_35.hex_c4.Thm_GlobalTheory_PointChernRel_coeff_neg_charpolyRev
-- name    : GlobalTheory.PointChernRel.coeff_neg_charpolyRev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:21:48.182165+00:00
-- url     : https://prove2.me/theorems/35c41b37-4147-5625-a8db-5bce8cc51ba1
-- title:
--   Point Chern Rel: coeff neg charpoly Rev
-- statement:
--   The Point Chern Rel construction uses the coeff neg charpoly Rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityGrassmannRelationOriginZero.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityGrassmannRelationOriginZero.lean#L52-L59

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecMulVecComm
import Definitions.hex_5e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffEqTensorSquareTopCoefficientStatement
import Definitions.hex_ec.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowGrassmannBlockCurvatureSupertraceZeroStatement
import Definitions.hex_d3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyRevMulCharpolyRevEqOneOfTracePowAddEqZerStatement
import Definitions.hex_6d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernCurvatureInvOneSubConjMulTransposeAtZeroStatement
import Definitions.hex_2d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityGrassmannRelationOriginZero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.PointChernRel.coeff_neg_charpolyRev {R : Type} [CommRing R] {m : ℕ} (M : Matrix (Fin m) (Fin m) R) (b : ℕ) :
    (-M).charpolyRev.coeff b = (-1) ^ b * M.charpolyRev.coeff b := by sorry
