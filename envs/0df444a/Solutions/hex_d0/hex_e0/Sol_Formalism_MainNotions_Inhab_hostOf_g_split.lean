-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.hostOf_g_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:59:58.3604+00:00
-- url     : https://prove2.me/submissions/8eb9f70a-b446-4781-9ecf-b33f53837d60

import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_2c.hex_2c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleNewtypesIdempotentZero
import Definitions.hex_64.hex_62.Def_Formalism_SharpRestriction_InertJacobiLevels_GenSplit
import Theorems.hex_7a.hex_03.Thm_P2M_Formalism_BasicNotions_Examples__g_split_of_db204bf4130a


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
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {s B : ℕ} (A : Arith B (4 * (2 * s + 15) * 9 + 1))
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u0 : _) (T Lw : ℕ) :
    ∀ k, (placesOver (hostOf A u0 T Lw).E ((hostOf A u0 T Lw).g k)).ncard =
      Module.finrank ℚ (hostOf A u0 T Lw).E := by
  have hM : 1 < 16 * A.q * A.d := by
    nlinarith [Nat.mul_pos A.hyp.1.pos A.hyp.2.1.pos]
  have hc : ∀ g : ℕ, g ≡ 1 [MOD 16 * A.q * A.d] → g % (16 * A.q * A.d) = 1 := by
    intro g hg
    have h1 : g % (16 * A.q * A.d) = 1 % (16 * A.q * A.d) := hg
    rw [Nat.mod_eq_of_lt hM] at h1
    exact h1
  refine g_split_of (hostOf A u0 T Lw) (fun k => ?_)
  fin_cases k
  · exact hc _ A.first_prime_modEq_one
  · exact hc _ A.second_prime_modEq_one
end Formalism.MainNotions.Inhab
