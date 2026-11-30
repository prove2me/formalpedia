-- Prove2me | solution 1 for GlobalTheory.GoodPtsModel.evI_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:55:51.7073+00:00
-- url     : https://prove2.me/submissions/0687e302-b983-442c-b07e-7afe4f9c2b16

import Mathlib
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
import Theorems.hex_3f.hex_bb.Thm_Formalism_L2_Pj_evalAt_one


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
open GlobalTheory GlobalTheory.GoodPtsModel
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GoodPts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable {la : HeightOneSpectrum (𝓞 c.F)}
namespace GlobalTheory.GoodPtsModel
theorem _root_.solution {T : CDVR} {io : c.F →+* T.Fr} (y : IntFr Xo c T io) : evI y 1 = 1 := by
  letI := io.toAlgebra
  exact evalAt_one _ _ _ y.2.1
end GlobalTheory.GoodPtsModel
