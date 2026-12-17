-- Prove2me | Theorems.hex_09.hex_b0.Thm_GlobalTheory_ShFam_InterpSmooth_contDiffOn_iff_re_im
-- name    : GlobalTheory.ShFam.InterpSmooth.contDiffOn_iff_re_im
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:09:53.031487+00:00
-- url     : https://prove2.me/theorems/09b07eec-ea21-5e01-b5a8-bf00b5d61c7c
-- title:
--   Interp Smooth: cont Diff On iff re im
-- statement:
--   The Interp Smooth construction uses the cont Diff On iff re im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenMetricSmoothOfHodge.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenMetricSmoothOfHodge.lean#L16-L22

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.InterpSmooth
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Set E'}

theorem GlobalTheory.ShFam.InterpSmooth.contDiffOn_iff_re_im {f : E' → ℂ} : ContDiffOn ℝ ∞ f U ↔
    ContDiffOn ℝ ∞ (fun v => (f v).re) U ∧ ContDiffOn ℝ ∞ (fun v => (f v).im) U := by sorry
