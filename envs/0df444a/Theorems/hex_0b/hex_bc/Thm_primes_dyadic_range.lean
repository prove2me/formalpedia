-- Prove2me | Theorems.hex_0b.hex_bc.Thm_primes_dyadic_range
-- name    : primes_dyadic_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:15:07.658791+00:00
-- url     : https://prove2.me/theorems/0bbc735d-646c-48e3-91c2-3031fc55620e
-- title:
--   primes dyadic range: primes dyadic range
-- statement:
--   The primes dyadic range construction uses the primes dyadic range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PrimesDyadicRS.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PrimesDyadicRS.lean#L7-L8

import Mathlib
import Definitions.hex_23.hex_11.Def_Formalism_PeriodIntegrals_PrimesDyadicRS
import Definitions.hex_1c.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_ClaimOfTwo
import Definitions.hex_72.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_RealIneq
import Definitions.hex_ca.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicPrimeIntervals_SmallNaturalNumbersBound
import Definitions.hex_38.hex_fb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PrimesDyadicRS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem primes_dyadic_range : PI.PrimesDyadicRS.Claim := by sorry
