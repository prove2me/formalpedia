-- Prove2me | Theorems.hex_38.hex_09.Thm_GlobalTheory_SWLink_LeviChart_diag_blocks
-- name    : GlobalTheory.SWLink.LeviChart.diag_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:24:26.442557+00:00
-- url     : https://prove2.me/theorems/38094e0a-b5ed-52d5-b929-421c3459f576
-- title:
--   Levi Chart: diag blocks
-- statement:
--   The Levi Chart construction uses the diag blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviChartBlockDiagonalAdjoint.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviChartBlockDiagonalAdjoint.lean#L28-L41

import Mathlib
import Definitions.hex_a5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixTwoByTwoFinTranspose
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviChartBlockDiagonalAdjoint
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.SWLit
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (UA incM ratU)
open GlobalTheory.WeilM (Darboux symp schA thetaSum UG)
open GlobalTheory.SiegelFormula (coord)
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SWLink
open GlobalTheory GlobalTheory.SWLink GlobalTheory.SWLink.LeviChart
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model

theorem GlobalTheory.SWLink.LeviChart.diag_blocks {R : Type} [CommRing R] {n : ℕ} (h2 : ∀ z : Matrix (Fin n) (Fin n) R, z + z = 0 → z = 0)
    {U : Matrix (Fin (n + n)) (Fin (n + n)) R} {Z Z' a b c d : Matrix (Fin n) (Fin n) R} (hZ : Z' * Z = 1)
    (h : U * blk4 1 Z 1 (-Z) = blk4 1 Z 1 (-Z) * blk4 a b c d) (hU : KeepsDiag finSumFinEquiv U) :
    c = 0 ∧ a = leviMat finSumFinEquiv U := by sorry
