-- Prove2me | solution 2 for GlobalTheory.HodgeOnDomain.smul_submatrix_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:37:58.128007+00:00
-- url     : https://prove2.me/submissions/ceb813b2-947d-4114-9781-814279a6ab56

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldedFramesParabolicRelation
import Definitions.hex_a5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramePointCombinationMatrix
import Definitions.hex_00.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCoefficientEqWeightRatio
import Definitions.hex_37.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCoefficientEqOmegaRatio
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier
  GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.FramePairGram
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory GlobalTheory.HodgeOnDomain
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HodgeOnDomain
theorem _root_.solution {m n : Type} (a : ℂ) (M : Matrix n n ℂ) (e : m → n) :
    (a • M).submatrix e e = a • M.submatrix e e := rfl
end GlobalTheory.HodgeOnDomain
