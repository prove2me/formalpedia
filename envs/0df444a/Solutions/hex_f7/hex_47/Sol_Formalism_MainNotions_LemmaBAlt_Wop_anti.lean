-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.Wop_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:12:03.218636+00:00
-- url     : https://prove2.me/submissions/7849d985-bbee-4663-998b-b06e1fae94f6

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
import Theorems.hex_b2.hex_0f.Thm_Formalism_MainNotions_LemmaBAlt_Wop_mul
import Theorems.hex_87.hex_aa.Thm_Formalism_MainNotions_LemmaBAlt_wedge_anticommute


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
variable {k : ℕ} {A : Type*} [CommRing A]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (x y : Fin k → A) : Wop x * Wop y = -(Wop y * Wop x) := by
  rw [Wop_mul, Wop_mul, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [wedge_anticommute, smul_neg, mul_comm (x b) (y a)]
end Formalism.MainNotions.LemmaBAlt
