-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.card_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:54:53.724064+00:00
-- url     : https://prove2.me/submissions/a9315dd8-19ce-40c2-aaba-c4d91c0f7f92

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_9d.hex_cc.Thm_Formalism_MainNotions_LemmaBAlt_B2_sum_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution (J : Finset (Fin (r + K))) : J.card = (Jp J).card + (Jt J).card := by
  rw [Finset.card_eq_sum_ones, sum_split, ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones]
end Formalism.MainNotions.LemmaBAlt.B2
