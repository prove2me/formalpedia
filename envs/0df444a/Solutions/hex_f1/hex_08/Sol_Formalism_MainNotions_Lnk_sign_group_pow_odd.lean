-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.sign_group_pow_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:37:43.311294+00:00
-- url     : https://prove2.me/submissions/95eeb24f-ea7d-42fe-adb4-67747e0a403a

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
import Theorems.hex_d7.hex_6d.Thm_Formalism_MainNotions_Lnk_sign_group_sq_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br NumberField
  IsDedekindDomain
variable (D : D7)
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (g : G0) {i : ℕ} (hi : Odd i) : g ^ i = g := by
  obtain ⟨k, rfl⟩ := hi
  rw [pow_succ, pow_mul, sign_group_sq_eq_one, one_pow, one_mul]
end Formalism.MainNotions.Lnk
