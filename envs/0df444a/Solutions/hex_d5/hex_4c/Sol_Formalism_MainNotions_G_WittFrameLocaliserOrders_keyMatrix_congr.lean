-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.keyMatrix_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:11.419086+00:00
-- url     : https://prove2.me/submissions/049f1a68-c891-41ed-b33c-f88fcc78e00d

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {R : Type} [CommRing R] {r : ℕ} {ts ts' : Fin r → R} {u u' : R}
    {T T' : Matrix (Fin r) (Fin r) R} {b b' : Fin r → R} (h1 : ts = ts') (h2 : u = u') (h3 : T = T') (h4 : b = b') :
    Formalism.CountingSumsFrames.borderedMatrix r ts u T b = Formalism.CountingSumsFrames.borderedMatrix r ts' u' T' b' := by
  subst h1 h2 h3 h4; rfl
end Formalism.MainNotions.G.WittFrameLocaliserOrders
