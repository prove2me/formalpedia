-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.brRen_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:10:19.376431+00:00
-- url     : https://prove2.me/submissions/8b4294d7-c4d1-4a74-86d5-ea939ff54f29

import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Definitions.hex_41.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrRenExpandMonomial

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
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
variable {K : Type} [Field K] {r : ℕ}
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution : Function.Injective (fun a : Fin r => ((), a)) := fun a b h => congrArg Prod.snd h
end Formalism.MainNotions.PlaneGram
