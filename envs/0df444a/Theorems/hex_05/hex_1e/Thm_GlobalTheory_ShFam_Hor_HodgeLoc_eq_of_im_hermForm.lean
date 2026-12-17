-- Prove2me | Theorems.hex_05.hex_1e.Thm_GlobalTheory_ShFam_Hor_HodgeLoc_eq_of_im_hermForm
-- name    : GlobalTheory.ShFam.Hor.HodgeLoc.eq_of_im_hermForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:06:58.259606+00:00
-- url     : https://prove2.me/theorems/051e4cdf-acdc-5394-96ac-9f90ca71cee8
-- title:
--   Hodge Loc: eq of im herm Form
-- statement:
--   The Hodge Loc construction uses the eq of im herm Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogChartLinearIndependent.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LogChartLinearIndependent.lean#L48-L60

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantPeriodMarkingUniversalCover
import Definitions.hex_e5.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannFormFramePoint
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtPtFOfEigFrame
import Definitions.hex_87.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogChartLinearIndependent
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
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.HodgeLoc
open GlobalTheory.ArcQ

theorem GlobalTheory.ShFam.Hor.HodgeLoc.eq_of_im_hermForm {g r : ℕ} {v : Fin r → Fin g → ℂ} (hv : Submodule.span ℝ (Set.range v) = ⊤)
    {H₁ H₂ : Matrix (Fin g) (Fin g) ℂ} (h : ∀ m m', (hermForm H₁ (v m) (v m')).im = (hermForm H₂ (v m) (v m')).im) :
    H₁ = H₂ := by sorry
