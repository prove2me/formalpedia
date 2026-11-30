-- Prove2me | Theorems.hex_2f.hex_c5.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_adPhys_one__e9f6c1f71bd7
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_adPhys_one__e9f6c1f71bd7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:34:27.351539+00:00
-- url     : https://prove2.me/theorems/2fc5ae47-b05d-56c7-9876-aad23643b625
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap ad Phys one  e9f6c1f71bd7: P2 M Reciprocity Theory Chart Restriction DS TRGap ad Phys one  e9f6c1f71bd7
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap ad Phys one  e9f6c1f71bd7 construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap ad Phys one  e9f6c1f71bd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L200-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L200-L201

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Definitions.hex_ec.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FfExpWedgeHasDeriv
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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_adPhys_one__e9f6c1f71bd7 (w : Fin n × Fin n → ℂ) : adPhys ε 1 w = w := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«adPhys_one'» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_adPhys_one__e9f6c1f71bd7
