-- Prove2me | solution 1 for GlobalTheory.FieldBC.totalDegree_map_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:47:26.270996+00:00
-- url     : https://prove2.me/submissions/049d73d8-d188-4f91-90c3-5f2f60a8fb2a

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionPolynomialExpressionCoeffFieldExtensio

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FieldBC
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldBC
namespace GlobalTheory.FieldBC
theorem _root_.solution {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (hf : Function.Injective f) (P : MvPolynomial σ R) :
    (MvPolynomial.map f P).totalDegree = P.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective P hf]
end GlobalTheory.FieldBC
