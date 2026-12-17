-- Prove2me | Theorems.hex_08.hex_08.Thm_GlobalTheory_GoodMetric_Model_not_goodBound_normSq
-- name    : GlobalTheory.GoodMetric.Model.not_goodBound_normSq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:34:16.113306+00:00
-- url     : https://prove2.me/theorems/08087e48-7a34-5a27-b3f8-375066fc059b
-- title:
--   Model: not good Bound norm Sq
-- statement:
--   The Model construction uses the not good Bound norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AntisymmFibrePointThree.lean#L84-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/AntisymmFibrePointThree.lean#L84-L99

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothOfAlgClosedUnif
import Definitions.hex_8f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGradedLineDivisorsFullFlag
import Definitions.hex_9e.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointThree_9b6de36c8751b777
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory MvPolynomial
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.Model

theorem GlobalTheory.GoodMetric.Model.not_goodBound_normSq (c : ℝ) (N : ℕ) {v : V 1} (h0 : v ≠ 0) (h : Real.log ‖v‖ < -|c|) :
    ¬ GoodBound Finset.univ c N (fun u : V 1 => (Matrix.of fun _ _ => ((‖u‖ ^ 2 : ℝ) : ℂ) : Matrix (Fin 1) (Fin 1) ℂ)) v := by sorry
