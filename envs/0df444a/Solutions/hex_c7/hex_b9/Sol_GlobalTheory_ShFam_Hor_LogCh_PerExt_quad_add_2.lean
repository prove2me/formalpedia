-- Prove2me | solution 2 for GlobalTheory.ShFam.Hor.LogCh.PerExt.quad_add
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T02:35:32.64466+00:00
-- url     : https://prove2.me/submissions/35aaaa0c-4599-479c-afcc-ab0f6f4727ac

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_dd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExponentialOfSemiAbelianFibreLinearChange
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosSemidefRealOfIntQuadFormNonnegStatement
import Definitions.hex_2c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonodromyMatrixDotProductNonnegIntegralStatement
import Definitions.hex_09.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodQuadFormExtendsHolomorphicPunctPolydiscStatement
import Definitions.hex_aa.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMatrixBoundaryExtensionMonodromyPosSemidef
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single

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
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory.ShFam.Hor GlobalTheory.CxPts
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.ShFam.Hor.LogCh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.PerExt
theorem _root_.solution {R : Type} [CommRing R] {g : ℕ} (M : Matrix (Fin g) (Fin g) R) (i j : Fin g) :
    dotProduct (Pi.single i 1 + Pi.single j 1) (M.mulVec (Pi.single i 1 + Pi.single j 1)) =
      M i i + M i j + M j i + M j j := by
  simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  ring
