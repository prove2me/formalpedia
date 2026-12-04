-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.Base.mod_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:50:33.074166+00:00
-- url     : https://prove2.me/submissions/5488c29d-b07d-4edf-af9c-8578a67cc923

import Definitions.hex_8a.hex_95.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldMemLevelOfCoprime
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Theorems.hex_93.hex_1b.Thm_Formalism_MainNotions_Inhab_Base_one_lt_cond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField IsDedekindDomain
open scoped Pointwise
variable {R : Ranks} {x eps Cp CT : ℝ} (B : Base R x eps Cp CT)
open Formalism.MainNotions.Inhab.Base
namespace Formalism.MainNotions.Inhab.Base
theorem _root_.solution {g : ℕ} (hg : g ≡ 1 [MOD B.condN]) : g % (B.QS * B.q * B.d) = 1 := by
  have h1 : g % B.condN = 1 % B.condN := hg
  rw [Nat.mod_eq_of_lt B.one_lt_cond] at h1
  exact h1
end Formalism.MainNotions.Inhab.Base
