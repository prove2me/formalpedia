-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.kapD_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:03:45.59445+00:00
-- url     : https://prove2.me/submissions/220f44e3-370f-4a36-a6df-2d4876f03c37

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_5a.hex_98.Thm_Formalism_MainNotions_PlaneGram_Br_dO_gO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution : (toData Dt).kapD p = Dt.kp := by
  unfold TwistData.kapD PlaneGramData.SignedChainData.kp
  exact (Fintype.sum_equiv (gO Dt) (fun x => (r : ℝ) * lg p r (Dt.d x))
    (fun y => (r : ℝ) * lg p r ((toData Dt).dO y))
    (fun x => congrArg (fun n => (r : ℝ) * lg p r n) (dO_gO Dt x).symm)).symm
end Formalism.MainNotions.PlaneGram.Br
