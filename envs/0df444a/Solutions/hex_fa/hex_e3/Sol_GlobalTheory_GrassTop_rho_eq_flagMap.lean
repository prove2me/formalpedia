-- Prove2me | solution 1 for GlobalTheory.GrassTop.rho_eq_flagMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:30:13.855485+00:00
-- url     : https://prove2.me/submissions/6d0a344e-b3c6-4dcc-aa89-f12bd7812430

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_bc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegFlFlagMapRenamePerm
import Definitions.hex_c6.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernRootSubstitutionWeightLineBundleEqLinRoot
import Definitions.hex_68.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqFlagDegreeWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
open GlobalTheory GlobalTheory.GrassTop
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.GrassTop
theorem _root_.solution (H : Host E) (Dw : Datum H) : rho H Dw = GlobalTheory.Schubert.flagMap Dw := rfl
end GlobalTheory.GrassTop
