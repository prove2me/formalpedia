-- Prove2me | solution 1 for GlobalTheory.LieBase.ChartCoords.co_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:39:19.112612+00:00
-- url     : https://prove2.me/submissions/85e3fc9e-2017-4958-adad-7b675e19f2f5

import Mathlib
import Definitions.hex_e9.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieGramEqGramOf
import Definitions.hex_fa.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableLieEigenspaceFrame
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCoordinatesEqRationalMatrixValuesChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.LieBase GlobalTheory.CxPts GlobalTheory.Cartier
open Filter Topology
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieBase GlobalTheory.LieBase.ChartCoords
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
namespace GlobalTheory.LieBase.ChartCoords
theorem _root_.solution {R : Type} [CommRing R] {φ : c.F →+* R} {x : Sp R ⟶ Z.X} {f f' g : EigFrame Z φ x}
    (h : ∀ τ i, f'.v τ i = f.v τ i) (τ : E →+* ℂ) : f'.co g τ = f.co g τ :=
  EigFrame.co_eq fun i => by rw [funext (h τ)]; exact f.co_spec g τ i
end GlobalTheory.LieBase.ChartCoords
