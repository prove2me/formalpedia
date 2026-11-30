-- Prove2me | Theorems.hex_2c.hex_7c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sVec_eq_basis
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.sVec_eq_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:32:52.075407+00:00
-- url     : https://prove2.me/theorems/2c7c9fa6-6922-4a39-b13c-37ad8cefa14a
-- title:
--   TRGap: s Vec eq basis
-- statement:
--   The TRGap construction uses the s Vec eq basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L56-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L56-L81

import Definitions.hex_44.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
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
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.sVec_eq_basis (ε : Fin n → Bool) : ∃ c : ℂ, c ≠ 0 ∧ sVec ε = c • fockBasis n (sIdx ε) := by sorry
