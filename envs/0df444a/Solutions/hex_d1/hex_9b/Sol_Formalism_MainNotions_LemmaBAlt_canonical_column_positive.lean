-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.canonical_column_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:01:57.01828+00:00
-- url     : https://prove2.me/submissions/ef453dd6-e1d0-4521-94ff-1d9c01e9d8fb

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_7f.hex_5b.Thm_Formalism_MainNotions_LemmaBAlt_column_height_lt_iff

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
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {N n : ℕ} {mu : Fin (N + 1) → Fin n → ℤ} (hd : Dominant (pEnd mu)) {c : ℤ} (hc : 1 ≤ c) :
    Ican mu c = univ.filter fun m => c ≤ pEnd mu m := by
  unfold Ican; rw [if_pos hc]
  exact Finset.filter_congr fun m _ => column_height_lt_iff hd c m
end Formalism.MainNotions.LemmaBAlt
