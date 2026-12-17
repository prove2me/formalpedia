-- Prove2me | Theorems.hex_35.hex_8f.Thm_GlobalTheory_FrameGood_goodBound_submatrix
-- name    : GlobalTheory.FrameGood.goodBound_submatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:47:20.962481+00:00
-- url     : https://prove2.me/theorems/358f1141-feea-54d0-a879-a8c8ae92e09d
-- title:
--   Frame Good: good Bound submatrix
-- statement:
--   The Frame Good construction uses the good Bound submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordGoodGrowthBoundFrameChangeOrthogonalSumma.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordGoodGrowthBoundFrameChangeOrthogonalSumma.lean#L20-L32

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_41.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundCongrGermGramStatement
import Definitions.hex_71.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFrameChangeLocalBoundsStatement
import Definitions.hex_20.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundHolomorphicFrameChangeStatement
import Definitions.hex_b5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundBlocksOfBlockDiagonalStatement
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundFrameChangeOrthogonalSumma
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameGood
open ReciprocityTheory.L2DbarEstimates (V)

theorem GlobalTheory.FrameGood.goodBound_submatrix {n : ℕ} {K L : Type} [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L]
    (e : K ≃ L) {S : Finset (Fin n)} {c : ℝ} {N : ℕ} {G : V n → Matrix L L ℂ} {v : V n}
    (h : GoodBound S c N G v) : GoodBound S c N (fun u => (G u).submatrix e e) v := by sorry
