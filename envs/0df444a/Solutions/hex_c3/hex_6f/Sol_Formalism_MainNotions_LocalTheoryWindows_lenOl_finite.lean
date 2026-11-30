-- Prove2me | solution 1 for Formalism.MainNotions.LocalTheoryWindows.lenOl_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:30:58.132255+00:00
-- url     : https://prove2.me/submissions/f374b0eb-e7d7-4bc9-8ffc-12d124b5fa51

import Mathlib
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_98.hex_e7.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ColTwoStep
import Definitions.hex_d2.hex_68.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_ArcExp
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Theorems.hex_f7.hex_10.Thm_Formalism_MainNotions_LocalTheoryWindows_OL_quot_finite
import Theorems.hex_b0.hex_7c.Thm_Formalism_MainNotions_LocalTheoryWindows_len_finite_of_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalTheoryWindows
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.LocalTheoryWindows
theorem _root_.solution (P : LocPrime l) (K LL : FinExt l) :
    ∃ k : ℕ, lenOl (P.PD K) (O := ↥(OL LL)) = (k : ℕ∞) := by
  unfold lenOl
  rw [P.PD_p K]
  have := OL_quot_finite LL
  exact len_finite_of_finite _ _
end Formalism.MainNotions.LocalTheoryWindows
