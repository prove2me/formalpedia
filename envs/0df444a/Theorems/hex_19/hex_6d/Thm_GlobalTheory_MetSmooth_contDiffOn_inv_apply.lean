-- Prove2me | Theorems.hex_19.hex_6d.Thm_GlobalTheory_MetSmooth_contDiffOn_inv_apply
-- name    : GlobalTheory.MetSmooth.contDiffOn_inv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:47:37.805475+00:00
-- url     : https://prove2.me/theorems/196d8020-3fbe-5c68-b70c-7563a6cbea3e
-- title:
--   Met Smooth: cont Diff On inv apply
-- statement:
--   The Met Smooth construction uses the cont Diff On inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricsSmooth.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricsSmooth.lean#L28-L38

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_c7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFramesStatement
import Definitions.hex_ee.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvarianceStatement
import Definitions.hex_85.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameDomainCoordinatesHolomorphicStatement
import Definitions.hex_3b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricsSmooth
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.MetSmooth
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : Type*} [Fintype n] [DecidableEq n] {B : Set V}
  {M : V → Matrix n n ℂ}

theorem GlobalTheory.MetSmooth.contDiffOn_inv_apply (h : ∀ a b, ContDiffOn ℝ ∞ (fun v => M v a b) B) (hd : ∀ v ∈ B, IsUnit (M v).det) (a b : n) :
    ContDiffOn ℝ ∞ (fun v => (M v)⁻¹ a b) B := by sorry
