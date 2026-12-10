-- Prove2me | solution 1 for P2M_GlobalTheory_CtrFil_lie_apply__98a62f4f4813
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T08:13:13.520395+00:00
-- url     : https://prove2.me/submissions/8ae11b71-d298-44e7-8628-a97748936437

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.CtrFil
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)
  (v : Derivation R B B)
namespace GlobalTheory.CtrFil
theorem _root_.solution (x : DR R B) : lie v x = dDR R B (ctr v x) + ctr v (dDR R B x) := rfl
end GlobalTheory.CtrFil
