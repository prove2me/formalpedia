-- Prove2me | solution 1 for GlobalTheory.FlagMove.exists_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:09:14.376038+00:00
-- url     : https://prove2.me/submissions/d520ba03-51b2-4ca3-83e9-6a2a2861c8fd

import Mathlib
import Definitions.hex_31.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairBaseIff
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_46.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedSections
import Definitions.hex_e7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixUniqueUpToTriangular
import Definitions.hex_9d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixOfAdaptedCoordinates
import Definitions.hex_1e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixChangeOfFrame
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetTrans
import Theorems.hex_3c.hex_62.Thm_GlobalTheory_FlagMove_isEigTan_comb
import Theorems.hex_26.hex_e0.Thm_Formalism_L2_Pj_tanLinG
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ce.hex_e2.Thm_GlobalTheory_FlagSec_indep_of_isEigBasis
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TwoLat GlobalTheory.FlagCov
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagMove
open GlobalTheory.FlagCls GlobalTheory.TangentOrigin GlobalTheory.ShFam.Pad.Guard
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
  {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H}
  {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} {Oz : Type} [CommRing Oz]
  {β : Oz →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}
  {K : Type} [CommRing K] {φ : c.F →+* K} {x : Sp K ⟶ Z.X} {τ : E →+* ℂ} {m : ℕ}
  {u u' : Fin m → (Sp (DualNumber K) ⟶ Z.t.G.left)}
namespace GlobalTheory.FlagMove
theorem _root_.solution (hu : IsEigBasis Z φ x τ u) (hu' : IsEigBasis Z φ x τ u') {U : Matrix (Fin m) (Fin m) K}
    (hU : ∀ a, IsCombAtG Z.t x u' (U a) (u a)) {cf : Fin m → K} {w : Sp (DualNumber K) ⟶ Z.t.G.left}
    (h : IsCombAtG Z.t x u' cf w) : ∃ d, IsCombAtG Z.t x u d w ∧ cf = Matrix.vecMul d U := by
  obtain ⟨d, hd, -⟩ := hu.2 w (isEigTan_comb hu'.1 h)
  refine ⟨d, hd, ?_⟩
  have := tanLinG u' (fun j => (hu'.1 j).1) u U.transpose d w hU hd
  rw [Matrix.mulVec_transpose] at this
  exact FlagSec.indep_of_isEigBasis hu' _ _ _ h this
end GlobalTheory.FlagMove
