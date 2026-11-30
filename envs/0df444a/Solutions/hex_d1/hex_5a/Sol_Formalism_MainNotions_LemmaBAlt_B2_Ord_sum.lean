-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.Ord.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:22:44.385652+00:00
-- url     : https://prove2.me/submissions/227b6f44-2bed-4414-9e18-e30037c91e6c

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
theorem _root_.solution {ι : Type*} {b : ℕ} {s : Finset ι} {f : ι → MvPolynomial σ R} (h : ∀ i ∈ s, Ord wv b (f i)) :
    Ord wv b (∑ i ∈ s, f i) := fun m hm => by
  rw [coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi m hm
end Ord
end Formalism.MainNotions.LemmaBAlt.B2
