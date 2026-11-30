-- Prove2me | Theorems.hex_00.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_cpV_cmV__Multi_730692fc6b4e
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_cpV_cmV__Multi_730692fc6b4e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:34:25.156726+00:00
-- url     : https://prove2.me/theorems/00dd7476-f18a-579c-a436-da9a36800591
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap cp V cm V  Multi 730692fc6b4e: P2 M Reciprocity Theory Chart Restriction DS TRGap cp V cm V  Multi 730692fc6b4e
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap cp V cm V  Multi 730692fc6b4e construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap cp V cm V  Multi 730692fc6b4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L51-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L51-L74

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_cpV_cmV__Multi_730692fc6b4e (u w : Fin n × Fin n → ℂ) : ∀ (p : ℕ) (v : Fin p → (Fin n × Fin n → ℂ)),
    cpV u (cmV w (ExteriorAlgebra.ιMulti ℂ p v)) =
      ∑ i, dualV w (v i) • ExteriorAlgebra.ιMulti ℂ p (Function.update v i u)
  := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«cpV_cmV_ιMulti» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_cpV_cmV__Multi_730692fc6b4e
