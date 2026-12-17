-- Prove2me | solution 2 for GlobalTheory.PointChern.isUnit_det_one_sub_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:17:52.889484+00:00
-- url     : https://prove2.me/submissions/f651a47e-4644-4251-8cab-7d2152f9d66a

import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_b8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedDomainModelGramContDiffIsUnit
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
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.PointChern
open GlobalTheory.HermFrame Matrix
open scoped ComplexOrder
theorem _root_.solution {p q : ℕ} (z : Matrix (Fin p) (Fin q) ℂ) (h : (1 - zᴴ * z).PosDef) :
    IsUnit (1 - zᴴ * z).det := by
  first
  | exact (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  | classical exact (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
