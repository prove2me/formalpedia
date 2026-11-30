-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.sizes_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:12:09.916124+00:00
-- url     : https://prove2.me/submissions/be77796a-8e3d-4265-af43-53b4da22a002

import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Theorems.hex_64.hex_a5.Thm_Formalism_MainNotions_LemmaBAlt_size_of_path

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
theorem _root_.solution {n N : ℕ} {LL : Letters (Fin N)} {b b' : Fin N → ℕ} (P : PPath n N LL b) (P' : PPath n N LL b')
    (h : ∀ i, ∑ a, P.mu i a = ∑ a, P'.mu i a) : b = b' := by
  funext i
  have h1 := size_of_path P i
  have h2 := size_of_path P' i
  rw [h, h] at h1
  exact Int.natCast_inj.1 (h1.trans h2.symm)
end Formalism.MainNotions.LemmaBAlt
