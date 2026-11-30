-- Prove2me | Theorems.hex_06.hex_ec.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_rel_key_high
-- name    : Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.rel_key_high
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:47:52.216391+00:00
-- url     : https://prove2.me/theorems/06ece203-deba-4794-b295-517acda63c50
-- title:
--   Zeta Nonvanishing Criteria: rel key high
-- statement:
--   The Zeta Nonvanishing Criteria construction uses the rel key high property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L27-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EisensteinCokernelLengths/FactorialValuationBounds/DistinguishedPowMemSpanOfTrichotomy.lean#L27-L50

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_eb.hex_81.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_DistinguishedPowMemSpanOfTrichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
variable {A : Type} [CommRing A]

theorem Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.rel_key_high (X l : A) (M η E : ℕ) :
    ∀ j c i : ℕ, (E ≤ c ∨ η ≤ i ∨ E + η ≤ c + j + i + 1) →
      l ^ c * X ^ (M + j) * (X + l) ^ i ∈ Ideal.span {l ^ E, X ^ M * (X + l) ^ η} := by sorry
