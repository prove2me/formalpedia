-- Prove2me | Theorems.hex_08.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_comp_involute
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.ff_comp_involute
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:17.325398+00:00
-- url     : https://prove2.me/theorems/08d4ed8a-ace1-5028-8d92-ba97534154c1
-- title:
--   TRGap: ff comp involute
-- statement:
--   The TRGap construction uses the ff comp involute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L72-L76

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.ff_comp_involute (k : Matrix (Fin n) (Fin n) ℂ) :
    (ff ε k).comp CliffordAlgebra.involute = CliffordAlgebra.involute.comp (ff ε k) := by sorry
