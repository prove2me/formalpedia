-- Prove2me | Theorems.hex_08.hex_53.Thm_Formalism_BasicNotions_Host_card_bad_sdiff_le
-- name    : Formalism.BasicNotions.Host.card_bad_sdiff_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:31:19.634856+00:00
-- url     : https://prove2.me/theorems/0853ca39-ed3a-485c-b9e1-d4ed0cdf6ae6
-- title:
--   Host: card bad sdiff le
-- statement:
--   The Host construction uses the card bad sdiff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadPrimes.lean#L56-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadPrimes.lean#L56-L72

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)

theorem Formalism.BasicNotions.Host.card_bad_sdiff_le (S : Finset ℕ) :
    ((Nat.primeFactors (2 * (discr H.E).natAbs) ∪ S) \ H.small).card ≤ S.card + 2 := by sorry
