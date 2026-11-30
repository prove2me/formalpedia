-- Prove2me | Theorems.hex_0f.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_exp_wedge_hasDeriv
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.ff_exp_wedge_hasDeriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:34:23.073002+00:00
-- url     : https://prove2.me/theorems/0f70ce9c-00a9-5eba-a5d5-b8e49102bcc9
-- title:
--   TRGap: ff exp wedge has Deriv
-- statement:
--   The TRGap construction uses the ff exp wedge has Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L231-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/FfExpWedgeHasDeriv.lean#L231-L258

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.ff_exp_wedge_hasDeriv {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X) (p : ℕ)
    (v : Fin p → (Fin n × Fin n → ℂ)) :
    HasDerivAt (fun t : ℝ => (fockBasis n).equivFun
        (ff ε (NormedSpace.exp ((t : ℂ) • X)) (ExteriorAlgebra.ιMulti ℂ p v)))
      ((fockBasis n).equivFun (sgX ε X (ExteriorAlgebra.ιMulti ℂ p v))) 0 := by sorry
