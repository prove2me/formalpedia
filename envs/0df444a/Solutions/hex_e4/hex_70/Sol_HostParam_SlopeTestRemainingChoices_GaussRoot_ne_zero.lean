-- Prove2me | solution 1 for HostParam.SlopeTestRemainingChoices.GaussRoot.ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:39:52.36063+00:00
-- url     : https://prove2.me/submissions/efd241d9-beb8-4689-9849-bfbc43e4bddc

import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_QuadraticCharacters_FieldOf
import Definitions.hex_6d.hex_d6.Def_Development_AutomorphicArithmetic_QuadraticCharacters_A0InfStabilizerTrivial
import Definitions.hex_e2.hex_5b.Def_Development_AutomorphicArithmetic_QuadraticCharacters_GaussRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
open HostParam
open HostParam.SlopeTestRemainingChoices HostParam.SlopeTestRemainingChoices.GaussRoot
namespace HostParam.SlopeTestRemainingChoices.GaussRoot
theorem _root_.solution {K : Type} [Field K] [CharZero K] {d : ℕ} (hd : d.Prime) {b : K}
    (hb : b ^ 2 = -(d : K)) : b ≠ 0 := by
  rintro rfl
  have : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
  apply this
  rw [← neg_eq_zero, ← hb]
  simp
end HostParam.SlopeTestRemainingChoices.GaussRoot
