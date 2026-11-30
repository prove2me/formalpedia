-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.HomD.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:10:34.626673+00:00
-- url     : https://prove2.me/submissions/1f2061e4-ba73-42de-98e0-9157ef86cd53

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree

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
variable {R : Type*} [CommRing R] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
namespace HomD
theorem _root_.solution {d : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin k) R} (hF : HomD d F) (hG : HomD d G) :
    HomD d (F + G) := by
  intro m hm i
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  · exact hF m h i
  · exact hG m h i
end HomD
end Formalism.MainNotions.LemmaBAlt
