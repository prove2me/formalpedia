-- Prove2me | Theorems.hex_39.hex_14.Thm_GlobalTheory_HodgeGramGen_sub3
-- name    : GlobalTheory.HodgeGramGen.sub3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:13:00.59223+00:00
-- url     : https://prove2.me/theorems/3914bf28-3005-5983-bee5-58383f53f32b
-- title:
--   Hodge Gram Gen: sub3
-- statement:
--   The Hodge Gram Gen construction uses the sub3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricGramHolomorphicFrameForm.lean#L165-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HodgeMetricGramHolomorphicFrameForm.lean#L165-L168

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricGramHolomorphicFrameForm
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.LieBase
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.HodgeSmooth
open ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.FramePairGram Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.PointChern
open GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.HodgeGramGen

theorem GlobalTheory.HodgeGramGen.sub3 {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (e₁ e₂ : m → n)
    (h : Function.Bijective e₂) :
    A.submatrix e₁ e₂ * B.submatrix e₂ e₂ * (A.submatrix e₁ e₂)ᴴ = (A * B * Aᴴ).submatrix e₁ e₁ := by sorry
