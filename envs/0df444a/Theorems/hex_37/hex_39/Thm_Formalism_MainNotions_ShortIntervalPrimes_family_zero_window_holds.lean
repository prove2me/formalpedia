-- Prove2me | Theorems.hex_37.hex_39.Thm_Formalism_MainNotions_ShortIntervalPrimes_family_zero_window_holds
-- name    : Formalism.MainNotions.ShortIntervalPrimes.family_zero_window_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:49:18.178078+00:00
-- url     : https://prove2.me/theorems/37393085-2550-51fe-9d88-4e9ac6c6b144
-- title:
--   Short Interval Primes: family zero window holds
-- statement:
--   The Short Interval Primes construction uses the family zero window holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/FamilyExplicitFormulaHolds.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/FamilyExplicitFormulaHolds.lean#L18-L20

import Definitions.hex_b4.hex_b3.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_ExplicitFormula
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_0e.hex_eb.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FamilyExplicitFormulaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes

theorem Formalism.MainNotions.ShortIntervalPrimes.family_zero_window_holds {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : ComplementTwoFamily Fm := by sorry
