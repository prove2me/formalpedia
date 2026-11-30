-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.Ord.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:59:02.265333+00:00
-- url     : https://prove2.me/submissions/322de99e-5284-4c4d-b7df-f8c82d40b372

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit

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
variable {σ : Type*} {R : Type*} [CommRing R] (wv : σ → ℕ)
variable {wv}
namespace Formalism.MainNotions.LemmaBAlt.B2
namespace Ord
theorem _root_.solution {b b' : ℕ} {f : MvPolynomial σ R} (h : Ord wv b f) (hb : b' ≤ b) : Ord wv b' f :=
  fun m hm => h m (lt_of_lt_of_le hm hb)
end Ord
end Formalism.MainNotions.LemmaBAlt.B2
