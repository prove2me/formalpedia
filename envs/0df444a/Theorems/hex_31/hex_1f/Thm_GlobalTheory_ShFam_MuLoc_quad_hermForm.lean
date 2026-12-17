-- Prove2me | Theorems.hex_31.hex_1f.Thm_GlobalTheory_ShFam_MuLoc_quad_hermForm
-- name    : GlobalTheory.ShFam.MuLoc.quad_hermForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:30:55.425617+00:00
-- url     : https://prove2.me/theorems/311fbed6-1fef-5260-9ce3-78aa7597ac85
-- title:
--   Mu Loc: quad herm Form
-- statement:
--   The Mu Loc construction uses the quad herm Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramBoundedByHodge.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramBoundedByHodge.lean#L19-L27

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_b7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegLogCoordLeRadiusStatement
import Definitions.hex_13.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordBoundLocalStatement
import Definitions.hex_d2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogChartLinearIndependentStatement
import Definitions.hex_21.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnLogChartStatement
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPositiveLogChartStatement
import Definitions.hex_0b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramBoundedByHodge
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MuLoc

theorem GlobalTheory.ShFam.MuLoc.quad_hermForm {g m : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (W : Fin m → Fin g → ℂ) (v : Fin m → ℂ) :
    star v ⬝ᵥ (Matrix.of fun b b' => ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (W b') (W b)) *ᵥ v =
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.hermForm Hm (∑ b, v b • W b) (∑ b, v b • W b) := by sorry
