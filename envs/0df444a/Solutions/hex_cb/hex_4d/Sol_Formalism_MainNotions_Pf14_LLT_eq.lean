-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.LLT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:12.196998+00:00
-- url     : https://prove2.me/submissions/d669b627-5abb-4150-a45f-f5ced7cb2e15

import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_00.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FlatSrc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (n' : ℕ) : LLT n' = flatLetters (vecE n') := rfl
end Formalism.MainNotions.Pf14
