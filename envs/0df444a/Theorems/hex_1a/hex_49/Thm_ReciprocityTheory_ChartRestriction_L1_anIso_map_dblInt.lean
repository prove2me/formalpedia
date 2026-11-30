-- Prove2me | Theorems.hex_1a.hex_49.Thm_ReciprocityTheory_ChartRestriction_L1_anIso_map_dblInt
-- name    : ReciprocityTheory.ChartRestriction.L1.anIso_map_dblInt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:09:33.699448+00:00
-- url     : https://prove2.me/theorems/1a499f54-096e-5e70-93d6-507b488ebe83
-- title:
--   L1: an Iso map dbl Int
-- statement:
--   The L1 construction uses the an Iso map dbl Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnIso.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/FgAnIso.lean#L15-L21

import Mathlib
import Definitions.hex_fa.hex_90.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnWp
import Definitions.hex_4e.hex_0a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgAnIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')

theorem ReciprocityTheory.ChartRestriction.L1.anIso_map_dblInt (e : PowerSeries K) :
    PowerSeries.map φ (C.dblInt e) = C.dblInt (PowerSeries.map φ e) := by sorry
