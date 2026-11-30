-- Prove2me | Theorems.hex_27.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sum_adD_eq_LX
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.sum_adD_eq_LX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:34:23.978216+00:00
-- url     : https://prove2.me/theorems/2775867f-610c-5705-a3fe-f24bf4aa49a3
-- title:
--   TRGap: sum ad D eq LX
-- statement:
--   The TRGap construction uses the sum ad D eq LX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L172-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L172-L198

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.sum_adD_eq_LX {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X) (w : Fin n × Fin n → ℂ)
    (x : Fin n × Fin n) : ∑ y, adD ε X x y * w y = LX ε X w x := by sorry
