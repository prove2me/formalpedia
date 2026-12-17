-- Prove2me | solution 1 for GlobalTheory.ModelMetricReg.det_one_sub_mul_conjTranspose_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:39:42.089052+00:00
-- url     : https://prove2.me/submissions/4e58505e-3b26-4aa3-9664-ebba0089a8a9

import Mathlib
import Definitions.hex_fe.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointPoly
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_2c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopChernDensityInvariantHolomorphicFrameChange
import Definitions.hex_36.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformisationComponentEqOfSameModulusPoint
import Definitions.hex_88.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedDomainModelMetricContDiffAtAndIsUnit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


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
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open MeasureTheory Formalism.DegreeFormula GlobalTheory.TrueCx
open scoped Matrix
open GlobalTheory GlobalTheory.ModelMetricReg
open scoped ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.ModelMetricReg
theorem _root_.solution {p q : ℕ} (z : Matrix (Fin p) (Fin q) ℂ)
    (hz : (1 - zᴴ * z).PosDef) : (1 - z * zᴴ).det ≠ 0 := by
  rw [Matrix.det_one_sub_mul_comm]
  exact hz.det_pos.ne'
end GlobalTheory.ModelMetricReg
