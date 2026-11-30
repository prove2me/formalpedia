-- Prove2me | Theorems.hex_0c.hex_cf.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_priceBound_of_largePrimes_of_smallPrimes
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.priceBound_of_largePrimes_of_smallPrimes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:40:33.910085+00:00
-- url     : https://prove2.me/theorems/0ccf7f1e-b4f9-5063-b708-1f7b6d5ed88a
-- title:
--   Pf: price Bound of large Primes of small Primes
-- statement:
--   The Pf construction uses the price Bound of large Primes of small Primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PriceBoundSmallPrimes.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/PriceBoundSmallPrimes.lean#L31-L35

import Definitions.hex_d4.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeNeedPrice
import Definitions.hex_6f.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundSmallPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.priceBound_of_largePrimes_of_smallPrimes (C₀ : ℝ) (h1 : PriceBoundLargePrimes C₀) (h2 : PriceBoundSmallPrimes) : PriceBound C₀ := by sorry
