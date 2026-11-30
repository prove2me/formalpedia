-- Prove2me | Theorems.hex_19.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_lf_dom_block
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.lf_dom_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:18:13.634647+00:00
-- url     : https://prove2.me/theorems/192b918d-6634-595d-96a3-6aed94543a78
-- title:
--   TRGap: lf dom block
-- statement:
--   The TRGap construction uses the lf dom block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/ExistsNonzeroPhysicalHighestWeightVectorTensFock.lean#L12-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/ExistsNonzeroPhysicalHighestWeightVectorTensFock.lean#L12-L36

import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_f1.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_BlockAnti
import Definitions.hex_f5.hex_45.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_ExistsNonzeroPhysicalHighestWeightVectorTensFock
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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.lf_dom_block {ε : Fin n → Bool} {lam : Fin n → ℝ} (hlam : BlockAnti ε lam) :
    ∀ a b : Fin n, a < b → ε a = ε b →
      (lowK ε lam + (rhoHol ε - rhoN ε)) b ≤ (lowK ε lam + (rhoHol ε - rhoN ε)) a := by sorry
