-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.isDer_sgX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:28:38.619163+00:00
-- url     : https://prove2.me/submissions/03ea390a-ca93-4654-86fc-87e6d5d97850

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Definitions.hex_ec.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FfExpWedgeHasDeriv
import Theorems.hex_be.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_isDer_smul
import Theorems.hex_0d.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_isDer_sum
import Theorems.hex_15.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_isDer_sgE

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
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) : IsDer (sgX ε X) (LX ε X) :=
  isDer_sum _ fun a _ => isDer_sum _ fun b _ => isDer_smul _ (isDer_sgE a b)
end ReciprocityTheory.ChartRestriction.DS.TRGap
