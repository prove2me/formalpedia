-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.le_richLL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:17:38.477157+00:00
-- url     : https://prove2.me/submissions/b884b5df-03c1-494c-a13c-a88e5952245d

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoremOfUnramifiedLifting
import Definitions.hex_e1.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalCorollaryOfDeRham
import Theorems.hex_87.hex_2b.Thm_Formalism_MainNotions_WachCoordinates_Br_le_bigLL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Module
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln03
theorem _root_.solution (K LL : FinExt l) (m : ℕ) : LL.1 ≤ (richLL K LL m).1 := (le_bigLL K LL).trans le_sup_left
end Formalism.MainNotions.N.Ln03
