-- Prove2me | Theorems.hex_42.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_involute_exteriorPower
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.involute_exteriorPower
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:49:42.365746+00:00
-- url     : https://prove2.me/theorems/42aebf41-0f98-527b-8fe3-2a668fb2a582
-- title:
--   TRGap: involute exterior Power
-- statement:
--   The TRGap construction uses the involute exterior Power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteExteriorPower.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/InvoluteExteriorPower.lean#L11-L20

import Definitions.hex_7c.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TraceIntegralRestrict
import Definitions.hex_23.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteExteriorPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool} {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.involute_exteriorPower {p : ℕ} {w : Fock n} (hw : w ∈ ⋀[ℂ]^p (Fin n × Fin n → ℂ)) :
    CliffordAlgebra.involute w = ((-1 : ℂ) ^ p) • w := by sorry
