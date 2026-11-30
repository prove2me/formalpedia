-- Prove2me | Theorems.hex_15.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gs_basis_deg
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.gs_basis_deg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:29:19.814369+00:00
-- url     : https://prove2.me/theorems/15ef1797-2080-5941-aa52-a0f3fa66c2df
-- title:
--   TRGap: gs basis deg
-- statement:
--   The TRGap construction uses the gs basis deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L48-L54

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.gs_basis_deg (S : Finset (Fin (n * n))) : fockBasis n S ∈ ⋀[ℂ]^S.card (Fin n × Fin n → ℂ) := by sorry
